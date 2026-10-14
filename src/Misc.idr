module Misc

import Data.Nat
import Data.List.Elem
import Data.Vect
import Data.Vect.Elem
import System.Random
import Data.Fin
import Data.List1
import Data.List.Quantifiers
import Data.Vect.Quantifiers
import public Decidable.Equality
import Data.List
import Data.String
import Control.ANSI.SGR
import Control.Monad.State

%hide Data.Vect.Quantifiers.All.index

{-------------------------------------------------------------------------------
{-------------------------------------------------------------------------------
Various utilities necessary for TensorType, which don't fit anywhere else.
This file does not depend on any other file within this project.

Some of these feel like they should be in the Idris standard library
-------------------------------------------------------------------------------}
-------------------------------------------------------------------------------}

public export
constUnit : a -> Unit
constUnit _ = ()

public export
const2Unit : a -> b -> Unit
const2Unit _ _ = ()

public export
fromBool : Num a => Bool -> a
fromBool False = fromInteger 0
fromBool True = fromInteger 1

public export
applyWhen : Bool -> (a -> a) -> a -> a
applyWhen False f a = a
applyWhen True f a = f a

public export
runIf: HasIO io => Bool -> io () -> io ()
runIf True action = action
runIf False action = pure ()

public export
updateAt : DecEq a => (a -> b) -> (a, b) -> (a -> b)
updateAt f (i, val) i' = case decEq i i' of
  Yes _ => val
  No _ => f i'

||| Graph of a dependent function
public export
graph : {t : a -> Type} ->
  (g : (x : a) -> t x) ->
  a -> (x : a ** t x)
graph g x = (x ** g x)

||| Version of `map` for dependent function
||| Note that here `x : a` is identity in some sense, it comes from `f a`
public export
dependentMap : Functor f => {t : a -> Type} ->
  (g : (x : a) -> t x) ->
  f a -> f (x : a ** t x)
dependentMap g fa = (graph g) <$> fa

||| Dependent parametric traverse
public export
dTraverse : Applicative f =>
  ((p : pType) -> f (q p)) ->
  (xs : Vect n pType) ->
  f (All q xs)
dTraverse f [] = pure []
dTraverse f (p :: ps) = [| f p :: dTraverse f ps |]


||| The empty type has (vacuously) decidable equality
public export
DecEq Void where
  decEq x _ = absurd x

||| This should probably be in `Decidable.Equality`?
||| Though search cannot find this, so often we have to pass this explicitly
public export
[DecEqDPair] DecEq a => ((x : a) -> DecEq (p x)) => DecEq (DPair a p) where
  decEq (x ** px) (y ** py) = case decEq x y of
    Yes Refl => case decEq px py of
      Yes Refl => Yes Refl
      No contra => No (\Refl => contra Refl)
    No contra => No (\Refl => contra Refl)

namespace IsNo
  ||| The proof that a decidable property leads to a contradiction
  ||| `IsNo` is a type Idris can automatically synthesise, unlike `Not`
  ||| See example below
  public export
  data IsNo : Dec a -> Type where
    ItIsNo : {prop : Type} -> 
      {contra : Not prop} ->
      IsNo (No {prop=prop} contra)

  failing 
    thisOneFails : Not ("i" = "j")
    thisOneFails = %search
  
  thisOneDoesnt : IsNo (decEq "i" "j")
  thisOneDoesnt = %search

  public export
  [UninhabitedIsNoRefl] {x : a} -> DecEq a =>
    Uninhabited (IsNo (decEq x x)) where
    uninhabited y with (decEq x x)
      _ | (Yes _) with (y)
        _ | ItIsNo impossible
      _ | (No contra) = contra Refl
  
  public export 
  isNoSym : DecEq a => {x, y : a} -> IsNo (decEq x y) -> IsNo (decEq y x)
  isNoSym z with (decEq x y) | (decEq y x)
    _ | (No contra1) | (Yes prf) = absurd (contra1 (sym prf))
    _ | _           | (No contra) = ItIsNo 
  
  ||| Proof of inequality yields IsNo
  public export
  proofIneqIsNo : {x, y : a} -> DecEq a =>
    Not (x = y) -> IsNo (decEq x y)
  proofIneqIsNo f with (decEq x y)
    _ | (Yes prf) = absurd (f prf)
    _ | (No contra) = ItIsNo

namespace Maybe
  public export
  data IsNothing : Maybe a -> Type where
    ItIsNothing : IsNothing Nothing

  public export
  maybeVoidIsNothing : (x : Maybe Void) -> IsNothing x
  maybeVoidIsNothing Nothing = ItIsNothing
  maybeVoidIsNothing (Just v) = absurd v

  public export
  Uninhabited (IsNothing (Just x)) where
    uninhabited ItIsNothing impossible


namespace NotElem
  public export
  data NotElem : DecEq a => (x : a) -> (xs : Vect n a) -> Type where
    NotInEmptyVect : DecEq a => {0 x : a} -> NotElem x []
    NotInNonEmptyVect : DecEq a => {0 x, y : a} ->
      (xs : Vect n a) ->
      IsNo (decEq x y) ->
      (ne : NotElem x xs) =>
      NotElem x (y :: xs)
  
  public export
  notEqualNotElem : DecEq a =>
    {0 x, y : a} ->
    (neq : IsNo (decEq x y)) ->
    NotElem x [y]
  notEqualNotElem neq = NotInNonEmptyVect [] neq
  
  ||| If an element `i` is not in the singleton list `[j]`, then `j` is not in
  ||| the singleton list `[i]`
  public export
  notElemSym : DecEq a => {i, j : a} -> NotElem i [j] -> NotElem j [i]
  notElemSym (NotInNonEmptyVect [] isNo) = notEqualNotElem (isNoSym isNo)
  
  ||| If an element `i` is in the singleton list `[j]`, then `j` is in the 
  ||| singleton list `[i]`
  public export
  elemSym : {i, j : a} -> Vect.Elem.Elem i [j] ->
    Vect.Elem.Elem j [i]
  elemSym Here = Here


namespace Applicative
  ||| Tensorial strength
  public export
  strength : Applicative f => a -> f b -> f (a, b)
  strength a fb = [| (pure a, fb) |]
  

namespace VectFoldable
  ||| Implementation of Foldable for Vect that is denotationally equivalent to
  ||| one in Data.Vect, but which does not use `foldrImpl` and therefore
  ||| reduces in the typechecker
  public export
  [straightforward] Foldable (Vect n) where
    foldr f z [] = z
    foldr f z (x :: xs) = f x (foldr f z xs)

  ||| toList with a different foldable implementation
  public export
  toList' : Vect n a -> List a
  toList' = foldr @{straightforward} (::) []

  public export
  fromList' : (xs : List a) -> Vect (length xs) a
  fromList' [] = []
  fromList' (x :: xs) = x :: fromList' xs

||| Duplicate of utilities for Data.Vect in their Naperian form
namespace Vect
  public export
  sum : Num a => Vect n a -> a
  sum xs = foldr @{straightforward} (+) (fromInteger 0) xs
  
  -- Because of the way foldr for Vect is implemented in Idris 
  -- we have to use this approach below, otherwise allSuccThenProdSucc breaks
  public export 
  prod : Num a => Vect n a -> a
  prod xs = foldr @{straightforward} (*) (fromInteger 1) xs
  -- prod [] = fromInteger 1
  -- prod (x :: xs) = x * prod xs

  public export
  max : Ord a => Vect n a -> Maybe a
  max [] = Nothing
  max (x :: xs) = case max xs of
    Nothing => Just x
    Just y => Just (max x y)

  ||| Dual to concat from Data.Vect
  public export
  unConcat : {n, m : Nat} -> Vect (n * m) a -> Vect n (Vect m a)
  unConcat {n = 0} _ = []
  unConcat {n = (S k)} xs = let (f, s) = splitAt m xs
                            in f :: unConcat s

  ||| Trim a specified trailing value
  public export
  dropFromEnd : Eq a => a -> Vect n a -> List a
  dropFromEnd c row = reverse (dropWhile (== c) (reverse (toList row)))
  
  ||| Combination of `cons` and `snoc`: adds an element in front, and at the end
  public export
  consSnoc : Vect n a -> a -> a -> Vect (2 + n) a
  consSnoc xs a b = a :: snoc xs b
  
  ||| Pad a vector with a specified element to exactly `targetSize`
  public export
  padToSize : Vect size a -> (targetSize : Nat) -> a ->
    LTE size targetSize => 
    Vect targetSize a
  padToSize [] Z c = []
  padToSize [] (S k) c = c :: padToSize [] k c
  padToSize (x :: xs) (S k) c = x :: padToSize xs k c @{fromLteSucc %search}

  ||| Drop the first i elements of a vector
  ||| Analogous to Data.Vect.drop, except the index is Fin n instead of Nat
  public export
  drop : (i : Fin (S n)) -> Vect n a -> Vect (minus n (finToNat i)) a
  drop FZ xs = rewrite minusZeroRight n in xs
  drop (FS i) (x :: xs) = drop i xs
  
  namespace DropElem
    ||| Drop all the elements up and until the element `x` from a vector
    public export
    drop : (xs : Vect n a) ->
      (elem : Elem x xs) ->
      Vect (n `minus` (finToNat (FS (elemToFin elem)))) a
    drop {n=S k} (_ :: xs) Here = rewrite minusZeroRight k in xs
    drop (_ :: xs) (There later) = drop xs later


namespace List
  public export
  sum : Num a => List a -> a
  sum = foldr (+) (fromInteger 0) 

  public export
  prod : Num a => List a -> a
  prod = foldr (*) (fromInteger 1)

  public export
  listZip : List a -> List b -> List (a, b)
  listZip (x :: xs) (y :: ys) = (x, y) :: listZip xs ys
  listZip _ _ = []

  ||| Map each element along with its zero-based position in the list.
  public export
  mapWithIndex : (Nat -> a -> b) -> List a -> List b
  mapWithIndex f = go 0
    where
      go : Nat -> List a -> List b
      go _ []        = []
      go i (x :: xs) = f i x :: go (S i) xs

  ||| Split a list into consecutive chunks of size `n` (clamped to at least 1).
  ||| The final chunk may be shorter than `n`, this is why the length of the
  ||| list is needed as upper bound.
  public export
  chunksOf : (n : Nat) -> List a -> List (List a)
  chunksOf n xs = go (max 1 n) xs (length xs)
    where
      go : Nat -> List a -> (len : Nat) -> List (List a)
      go _  []          _     = []
      go _  ys@(_ :: _) Z     = [ys]
      go sz ys@(_ :: _) (S f) = case splitAt sz ys of
                                  (h, t) => h :: go sz t f
  
  public export
  max : Ord a => List a -> Maybe a
  max [] = Nothing
  max (x :: xs) = case max xs of
    Nothing => Just x
    Just y => Just (max x y)

  namespace NonEmpty
    public export
    max : Ord a => (xs : List a) -> (ne : NonEmpty xs) => a
    max [x] {ne=IsNonEmpty} = x
    max (x :: y :: xs) {ne=IsNonEmpty} = max x (max (y :: xs))

  ||| Trim a specified trailing value
  public export
  dropFromEnd : Eq a => a -> List a -> List a
  dropFromEnd c row = reverse (dropWhile (== c) (reverse row))

  ||| Combination of `cons` and `snoc`: adds an element in front, and at the end
  public export
  consSnoc : List a -> a -> a -> List a
  consSnoc xs x y = x :: snoc xs y

  ||| Pad a list with a specified element to at least `targetSize`
  public export
  padToSize : Nat -> a -> List a -> List a
  padToSize targetSize padValue xs =
    xs ++ replicate (minus targetSize (length xs)) padValue

  ||| Drop all the elements after the element `x` from a list
  public export
  dropAfterElem : (xs : List a) -> (elem : Elem x xs) -> List a
  dropAfterElem (x :: _) Here = [x]
  dropAfterElem (y :: xs) (There p) = y :: dropAfterElem xs p

namespace VectNaperianUtils
  ||| Analogue of `(::)`
  public export
  cons : x -> (Fin l -> x) -> (Fin (S l) -> x)
  cons x _ FZ = x
  cons _ f (FS k') = f k'

  -- dcons : x -> ((i : Fin k) -> i' i) -> ((i : Fin (S k)) -> i' (cons x i'))
  
  public export
  head : (Fin (S l) -> x) -> x
  head f = f FZ
  
  public export
  tail : (Fin (S l) -> x) -> (Fin l -> x)
  tail f = f . FS
  
  ||| All but the last element
  public export
  init : (Fin (S n) -> a) -> Fin n -> a
  init f x = f (weaken x)
  
  ||| Analogus to `Data.Vect.take`
  public export 
  takeFin : (s : Fin (S n)) -> Vect n a -> Vect (finToNat s) a
  takeFin FZ _ = []
  takeFin (FS s) (x :: xs) = x :: takeFin s xs

  public export
  sum : Num a => {n : Nat} -> (Fin n -> a) -> a
  sum {n = 0} _ = 0
  sum {n = (S k)} content = content FZ + sum (content . FS)

  public export
  prod : Num a => {n : Nat} -> (Fin n -> a) -> a
  prod = prod . tabulate

  public export
  toList : {n : Nat} -> (Fin n -> a) -> List a
  toList = toList' . tabulate

namespace FinArithmetic
  ||| Proof that subtracting from a successor is the same as taking the sucessor
  ||| of the subtraction
  public export
  minusSuccLTE : {n, m : Nat} -> LTE n m ->
    minus (S m) n = S (minus m n)
  minusSuccLTE {m = 0, n = 0} LTEZero = Refl
  minusSuccLTE {m = (S k), n = 0} LTEZero = Refl
  minusSuccLTE {m = (S k), n = (S left)} (LTESucc x) = minusSuccLTE x

  ||| A version of `weakenN` from Data.Fin with `n` on the other side of `+`
  public export
  weakenN' : (0 n : Nat) -> Fin m -> Fin (n + m)
  weakenN' n x = rewrite plusCommutative n m in weakenN n x

  ||| Variant of `weakenN` from `Data.Fin`, but for multiplication
  ||| Like shiftMul, but without changing the value of the index
  public export
  weakenMultN : {n : Nat} ->
    (m : Nat) -> {auto prf : IsSucc m} ->
    (i : Fin n) -> Fin (m * n)
  weakenMultN (S 0) {prf = ItIsSucc} i = rewrite multOneLeftNeutral n in i
  weakenMultN (S (S k)) {prf = ItIsSucc} i = weakenN' n (weakenMultN (S k) i)

  multRightUnit : (m : Nat) -> m * 1 = m
  multRightUnit 0 = Refl
  multRightUnit (S k) = cong S (multRightUnit k)

  multRightZeroCancel : (m : Nat) -> m * 0 = 0
  multRightZeroCancel 0 = Refl
  multRightZeroCancel (S k) = multRightZeroCancel k

  ||| Variant of `shift` from Data.Fin, but for multiplication
  ||| Given a stride and an index `i : Fin n`, it returns a stride-sized step
  ||| That is, it returns `stride * i` : Fin (stride * n)
  ||| Implemented by recursing on i, adding stride each time
  public export
  shiftMul : (stride : Nat) -> (prf : IsSucc stride) =>
    (i : Fin n) -> Fin (n * stride)
  shiftMul (S s) {prf = ItIsSucc} FZ = FZ
  shiftMul stride (FS i) = shift stride (shiftMul stride i)

  shiftMulTest : shiftMul {n=3} 5 1 = 5
  shiftMulTest = Refl

  ||| Analogue of `strengthen` from Data.Fin
  ||| Attempts to strengthen the bound on Fin (m + n) to Fin m
  ||| If it doesn't succeed, then returns the remainder in Fin n
  public export
  strengthenN : {m, n : Nat} -> Fin (m + n) -> Either (Fin m) (Fin n)
  strengthenN {m = 0} x = Right x
  strengthenN {m = (S k)} FZ = Left FZ
  strengthenN {m = (S k)} (FS x) with (strengthenN x)
    _ | (Left p) = Left $ FS p
    _ | (Right q) = Right q

  ||| Analogue of `finS` from `Data.Fin`, but without without wrapping
  ||| That is, `finS' last = last`
  public export
  finS' : {n : Nat} -> Fin n -> Fin n
  finS' {n = 1} x = x
  finS' {n = S (S k)} FZ = FS FZ
  finS' {n = S (S k)} (FS x) = FS (finS' x)
  --finS' {n = S _} x = case strengthen x of
  --    Nothing => x
  --    Just y => FS y

  finS'test1 : finS' {n=10} 4 = 5
  finS'test1 = Refl

  finS'lastIsLast : {n : Nat} -> finS' {n=S n} Fin.last = Fin.last
  finS'lastIsLast {n = 0} = Refl
  finS'lastIsLast {n = (S k)} = cong FS finS'lastIsLast

  ||| This can be implemented using `Data.Fin.Order`, but it doesn't seem worth
  ||| the effort, as the typechecker ends up needing a lot of extra hand holding
  public export
  lastBiggerThanOthers : {n : Nat} ->
    (i : Fin (S n)) ->
    So (Fin.last >= i)
  lastBiggerThanOthers {n = 0} FZ = Oh
  lastBiggerThanOthers {n = (S k)} FZ = Oh
  lastBiggerThanOthers {n = (S k)} (FS x) = lastBiggerThanOthers x
  
  -- lastBiggerThanOthers {n = 0} FZ = FromNatPrf LTEZero
  -- lastBiggerThanOthers {n = (S k)} FZ = FromNatPrf LTEZero
  -- lastBiggerThanOthers {n = (S k)} (FS x) = FSFinLTE (lastBiggerThanOthers x)

  ||| Adds two bounded numbers, bounds the result
  ||| That is, `addFinsBounded {n=5} 3 4 = 4`
  ||| `assert_smaller` is only needed for totality checking
  public export
  addFinsBounded : {n : Nat} -> Fin n -> Fin n -> Fin n
  addFinsBounded x FZ = x
  addFinsBounded x (FS y) = addFinsBounded (finS' x)
    (assert_smaller (FS y) (weaken y))

  finSTest : finS' {n = 5} 3 = 4
  finSTest = Refl

  finSTest2 : finS' {n = 5} 4 = 4
  finSTest2 = Refl

  ||| Divides a Fin by 2, rounding down
  ||| `half {n=10} 6 = 3`
  ||| `half {n=10} 5 = 2`
  ||| `half {n=10} 4 = 2`
  ||| `half {n=10} 3 = 1`
  ||| `half {n=10} 2 = 1`
  ||| `half {n=10} 1 = 0`
  public export
  half : Fin n -> Fin n
  half FZ = FZ
  half (FS FZ) = FZ
  half (FS (FS x)) = weaken (FS (half x))

  ||| Computes the midway index between two bounds
  public export
  mid : (low, high : Fin n) ->
    So (high >= low) =>
    Fin n
  mid FZ high = half high
  mid (FS x) (FS y) @{prf} = FS (mid x y)

  -- ||| There is a similar function in Data.Fin.Arith, which has the smallest
  -- ||| possible bound. This one does not, but has a simpler type signature.
  -- public export
  -- multFin : {m, n : Nat} -> Fin m -> Fin n -> Fin (m * n)
  -- multFin {n = (S _)} FZ y = FZ
  -- multFin {n = (S _)} (FS x) y = FinArith.(+) y (weaken (multFin x y))

public export
multSucc : {m, n : Nat} -> IsSucc m -> IsSucc n -> IsSucc (m * n)
multSucc {m = S m'} {n = S n'} ItIsSucc ItIsSucc = ItIsSucc

public export
allSuccThenProdSucc : (xs : List Nat) ->
  (ps : All IsSucc xs) =>
  IsSucc (prod xs)
allSuccThenProdSucc [] {ps = []} = ItIsSucc
allSuccThenProdSucc (_ :: xs') {ps = p :: _} = multSucc p (allSuccThenProdSucc xs')

public export
cumulativeSum : Traversable t => Num a => t a -> t a
cumulativeSum = evalState (the a 0) . traverse (\x => modify (+ x) >> get)

||| Data structure storing a lower and upper bound during a search
record Range (n : Nat) where
  constructor MkRange
  lowerBound : Fin n
  higherBound : Fin n
  {auto prf : So (higherBound >= lowerBound)}

||| Given a non-empty sorted vector `xs`, an element `x` and a lower and upper
||| bound, it finds the "right bin", i.e. the index of the smallest element 
||| between the bounds that's bigger than `x`
||| If `x` is bigger than the largest element, returns `Nothing`
||| `findBinBetween [2,7,10] 1 (MkRange 0 2) = Just 0`
||| `findBinBetween [2,7,10] 3 (MkRange 0 2) = Just 1`
||| `findBinBetween [2,7,10] 9 (MkRange 0 2) = Just 2`
||| `findBinBetween [2,7,10] 7 (MkRange 0 2) = Just 2`
||| `findBinBetween [2,7,10] 15 (MkRange 0 2) = Nothing`
||| `findBinBetween [1,2,3,4,5] 6 (MkRange 0 4) = Nothing`
||| Done using binary search
public export
findBinBetween : Ord a => {n : Nat} -> (is : IsSucc n) =>
  (xs : Vect n a) -> -- we assume this is sorted
  (x : a) ->
  (range : Range n) ->
  Maybe (Fin n)
findBinBetween {is = ItIsSucc {n=k}} xs x r@(MkRange lowInd highInd)
  = case x > index highInd xs of
  True => Nothing -- There are no elements bigger than `x`
  False => case x <= index lowInd xs of
    True => Just lowInd
    False => let midInd = mid lowInd highInd
             in case compare x (index midInd xs) of
               LT => let newRange = MkRange lowInd midInd {prf = believe_me ()}
                     in findBinBetween xs x (assert_smaller r newRange)
               EQ => Just (finS' midInd) -- we need the next index after the middle one
               GT => let newRange = MkRange (finS' midInd) highInd {prf = believe_me ()}
                     in findBinBetween xs x (assert_smaller r newRange)

namespace FindBinTests
  findBinTest1 : findBinBetween [2,7,10] 1 (MkRange 0 2) = Just 0
  findBinTest1 = Refl

  findBinTest2 : findBinBetween [2,7,10] 3 (MkRange 0 2) = Just 1
  findBinTest2 = Refl

  findBinTest3 : findBinBetween [2,7,10] 9 (MkRange 0 2) = Just 2
  findBinTest3 = Refl

  findBinTest4 : findBinBetween [2,7,10] 7 (MkRange 0 2) = Just 2
  findBinTest4 = Refl

  findBinTest5 : findBinBetween [2,7,10] 15 (MkRange 0 2) = Nothing
  findBinTest5 = Refl

  findBinTest6 : findBinBetween [1,2,3,4,5] 6 (MkRange 0 4) = Nothing
  findBinTest6 = Refl

||| Todo can this eventually be generalised to non-cubical tensors?
||| Given a non-empty sorted vector `xs` and an element `x` it finds the 
||| "right bin", i.e. the index of the smallest element that's bigger than `x`
||| If `x` is bigger than the highest element, returns `Nothing`
||| `findBin [2,7,10] 1 = Just 0`
||| `findBin [2,7,10] 3 = Just 1`
||| `findBin [2,4,6,8] 7 = Just 3`
public export
findBin : Ord a => {n : Nat} -> (is : IsSucc n) =>
  (xs : Vect n a) -> (x : a) -> Maybe (Fin n)
findBin {is = ItIsSucc {n=k}} xs x
  = findBinBetween xs x (MkRange 0 last {prf=lastBiggerThanOthers {n=k} 0})
 
public export
mkDepPairShow : Show a => (ss : (x : a) -> Show (b x)) => (DPair a b -> String)
mkDepPairShow = \(x ** y) => "\{show x} ** \{show (y)}"

public export
Show a => ((x : a) -> Show (b x)) => Show (DPair a b) where
   show = mkDepPairShow

namespace RandomUtils
  public export
  Random Unit where
    randomIO = pure ()
    randomRIO _ = pure ()

  public export
  Random a => Random b => Random (a, b) where
    randomIO = [| (randomIO, randomIO) |]
    randomRIO ((loA, loB), (hiA, hiB))
      = [| (randomRIO (loA, hiA), randomRIO (loB, hiB)) |]

namespace All
  namespace Vect
    public export
    rewriteAllMap : {xs : Vect n a} ->
      All p (f <$> xs) ->
      All (p . f) xs
    rewriteAllMap {xs = []} [] = []
    rewriteAllMap {xs = (x :: xs)} (a :: as) = a :: rewriteAllMap as

    public export
    rewriteAllMap' : {xs : Vect n a} ->
      All (p . f) xs ->
      All p (f <$> xs)
    rewriteAllMap' {xs = []} [] = []
    rewriteAllMap' {xs = (x :: xs)} (a :: as) = a :: rewriteAllMap' as
  
  namespace List
    public export
    rewriteAllMap : {xs : List a} ->
      All p (f <$> xs) ->
      All (p . f) xs
    rewriteAllMap {xs = []} [] = []
    rewriteAllMap {xs = (x :: xs)} (a :: as) = a :: rewriteAllMap as

  ||| Cnvert an all to a vector if it's made out of replicated things
  public export
  allToVect : Vect.Quantifiers.All.All p (replicate n a) -> Vect n (p a)
  allToVect [] = []
  allToVect (aa :: aaps) = aa :: allToVect aaps

  public export
  constantToVect : {xs : Vect n a} ->
    Vect.Quantifiers.All.All (const b) xs -> Vect n b
  constantToVect [] = []
  constantToVect (bb :: bbs) = bb :: constantToVect bbs

||| Isomorphism, at the moment not encoding the proofs that these are inverses
public export
record Iso (a, b : Type) where
  constructor MkIso
  forward : a -> b
  backward : b -> a

public export
idIso : Iso a a
idIso = MkIso id id

public export
voidIso : Iso Void (Fin 0)
voidIso = MkIso absurd absurd

||| Unit - Fin 1 isomorphism
public export
unitIso : Iso () (Fin 1)
unitIso = MkIso (const FZ) (const ())

public export
boolIso : Iso Bool (Fin 2)
boolIso = MkIso
  (\case False => 0; True => 1) 
  (\case 0 => False; 1 => True)

-- ||| Duplicate of `index` from Data.Vect.Quantifiers.All, but with an
-- ||| additional `public` export modifier
public export
index : (i : Fin k) -> Vect.Quantifiers.All.All p ts -> p (Vect.index i ts)
index FZ (x :: xs) = x
index (FS j) (x :: xs) = index j xs

||| `Fin n` without ordering, i.e. a set. Quotient not implemented, simply a 
||| wrapped around `Fin n` to make `Bag` and `List` containers not reduce to 
||| the same type. Once quotient containers are implemented this will not be
||| necessary.
public export
record FiniteSet (n : Nat) where
  constructor MkFiniteSet
  toFin : Fin n

namespace TerminalStyling
  ||| Used to color/style terminal output. Wraps a string in the given SGR 
  ||| attributes from `Control.ANSI.SGR`
  export
  styled : List SGR -> String -> String
  styled sgrs s = escapeSGR sgrs ++ s ++ escapeSGR [Reset]

  export
  dim : String -> String
  dim = styled [SetStyle Faint]

  export
  bold : String -> String
  bold = styled [SetStyle Bold]

  export
  cyan : String -> String
  cyan = styled [SetForeground Cyan]

  export
  yellow : String -> String
  yellow = styled [SetForeground Yellow]

  export
  green : String -> String
  green = styled [SetForeground Green]

{-

interface Comult (f : Type -> Type) a where
  comult : f a -> f (f a)

{shape : Vect n Nat} -> Num a => Comult (TensorA shape) a where
  comult t = ?eir

gg : TensorA [3] Double -> TensorA [3, 3] Double
gg (TS xs) = TS $ map ?fn ?gg_rhs_0

-- [1, 2, 3]
-- can we even do outer product?
-- we wouldn't need reduce, but something like multiply?
outer : {f : Type -> Type} -> {a : Type}
  -> (Num a, Applicative f, Algebra f a)
  => f a -> f a -> f (f a)
outer xs ys = let t = liftA2 xs ys
              in ?outer_rhs 
-}

|||| filter' works without `with`?
filter' : (a -> Bool) -> Vect n a -> (p ** Vect p a)
filter' p [] = (0 ** [])
filter' p (x :: xs) = case filter' p xs of 
  (_ ** xs') => if p x then (_ ** x :: xs') else (_ ** xs')

||| filter'' implemented with `with`
filter'' : (a -> Bool) -> Vect n a -> (p ** Vect p a)
filter'' p [] = (0 ** [])
filter'' p (x :: xs) with (filter' p xs)
  _ | (_ ** xs') = if p x then (_ ** x :: xs') else (_ ** xs')

{-
Prelude.absurd : Uninhabited t => t -> a
believe_me : a -> b
-}

namespace Linearity
  ll1 : {n : Nat} -> Vect n a -> Nat
  ll1 {n} _ = n
  
  -- Should this be detected as `using` the variable `n`?
  -- in pattern matching, we'd have to unify type of `xs` which has in itself `len`
  -- and `n` which in this case is computed to be `S len`?
  -- this step of `ll2` is decomposing `n` only one level down, but the entire recursion ends up using the entire `n`
  ll2 : {0 n : Nat} -> Vect n a -> Nat
  ll2 [] = 0
  ll2 {n=S t} (x :: xs) = 1 + ll2 xs



-- public export
-- filter : (elem -> Bool) -> Vect len elem -> (p ** Vect p elem)
-- filter p []      = ( _ ** [] )
-- filter p (x::xs) =
--   let (_ ** tail) = filter p xs
--    in if p x then
--         (_ ** x::tail)
--       else
--         (_ ** tail)

public export
filter2 : (a -> Bool) -> Vect len a -> Vect p a
filter2 f xs = ?filter2_rhs

-- ||| Splits xs at each occurence of delimeter (general version for lists)
-- public export
-- splitList : Eq a =>
--   (xs : List a) -> (delimeter : List a) -> (n : Nat ** Vect n (List a))
-- splitList xs delimeter = 
--   if delimeter == []
--     then (1 ** [xs]) -- Empty delimiter returns original list
--     else case isInfixOfList delimeter xs of
--       False => (1 ** [xs]) -- Delimiter not found, return original list
--       True => 
--         let (before, after) = breakOnList delimeter xs
--         in case after of
--           [] => (1 ** [before]) -- No more occurrences
--           _  => let (restCount ** restVect) = splitList (drop (length delimeter) after) delimeter
--                 in (S restCount ** before :: restVect)
--   where
--     -- Check if list starts with delimiter
--     isPrefixOfList : List a -> List a -> Bool
--     isPrefixOfList [] _ = True
--     isPrefixOfList _ [] = False
--     isPrefixOfList (d :: ds) (x :: xs) = d == x && isPrefixOfList ds xs
--     
--     -- Check if delimiter occurs anywhere in the list
--     isInfixOfList : List a -> List a -> Bool
--     isInfixOfList del [] = del == []
--     isInfixOfList del xs@(_ :: xs') = 
--       isPrefixOfList del xs || isInfixOfList del xs'
--     
--     -- Break list at first occurrence of delimiter
--     breakOnList : List a -> List a -> (List a, List a)
--     breakOnList del xs = breakOnListAcc del xs []
--       where
--         breakOnListAcc : List a -> List a -> List a -> (List a, List a)
--         breakOnListAcc del remaining acc = 
--           case isPrefixOfList del remaining of
--             True => (reverse acc, remaining)
--             False => case remaining of
--               [] => (reverse acc, [])
--               (c :: cs) => breakOnListAcc del cs (c :: acc)
-- 
-- ||| Splits xs at each occurence of delimeter (string version)
-- public export
-- splitString : (xs : String) -> (delimeter : String) -> (n : Nat ** Vect n String)
-- splitString xs delimeter = 
--   let (n ** result) = splitList (unpack xs) (unpack delimeter)
--   in (n ** pack <$> result)
-- 
-- ||| Simple string replacement function
-- public export
-- replaceString : String -> String -> String -> String
-- replaceString old new str = 
--   let chars = unpack str
--       oldChars = unpack old
--       newChars = unpack new
--   in pack (replaceInList oldChars newChars chars)
--   where
--     replaceInList : List Char -> List Char -> List Char -> List Char
--     replaceInList [] _ xs = xs
--     replaceInList old new [] = []
--     replaceInList old new xs@(x :: rest) =
--       if isPrefixOf old xs
--         then new ++ replaceInList old new (drop (length old) xs)
--         else x :: replaceInList old new rest