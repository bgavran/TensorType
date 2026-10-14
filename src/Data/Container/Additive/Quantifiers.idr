module Data.Container.Additive.Quantifiers

import Data.Vect
import Data.List.Quantifiers
import Data.Vect.Quantifiers

import Data.Container.Base.Definitions

import Data.Container.Additive.Object.Definition
import Data.ComMonoid

{-------------------------------------------------------------------------------
Quantifiers over a list and vector of additive containers, following the 
structure of of `Data.Container.Base.Quantifiers`.
The options are `All`/`Any` on shapes and on positions separately, but here we 
have only two valid combinations: `AllAll` and `AnyShpPos`.
-------------------------------------------------------------------------------}

namespace List
  public export
  shapes : {cs : List AddCont} -> All (.Shp) cs -> List (c : AddCont ** c.Shp)
  shapes [] = []
  shapes {cs = c :: _} (s :: ss) = (c ** s) :: shapes ss

  namespace AllShp
    ||| A position in every container, at its chosen shape
    public export
    AllPos : {cs : List AddCont} -> All (.Shp) cs -> Type
    AllPos ss = All (\cs => cs.fst.PosSet cs.snd) (shapes ss)

    public export
    head : {0 cs : List AddCont} -> {0 ss : All (.Shp) cs} ->
      AllPos {cs = c :: cs} (s :: ss) -> c.PosSet s
    head (p :: _) = p

    public export
    tail : {0 cs : List AddCont} -> {0 ss : All (.Shp) cs} ->
      AllPos {cs = c :: cs} (s :: ss) -> AllPos {cs} ss
    tail (_ :: ps) = ps

    public export
    allPosPlus : {cs : List AddCont} ->
      (s : All (.Shp) cs) ->
      AllPos s -> AllPos s -> AllPos s
    allPosPlus [] [] [] = []
    allPosPlus {cs = c :: _} (s :: ss) (l :: ls) (r :: rs)
      = plus (UMon c s) l r :: allPosPlus ss ls rs

    public export
    allPosNeutral : {cs : List AddCont} ->
      (s : All (.Shp) cs) ->
      AllPos s
    allPosNeutral {cs = []} [] = []
    allPosNeutral {cs = c :: _} (s :: ss)
      = neutral (UMon c s) :: allPosNeutral ss

    public export
    allPosComMonoid : {cs : List AddCont} ->
      (s : All (.Shp) cs) -> ComMonoid (AllPos s)
    allPosComMonoid s = MkComMonoid (allPosPlus s) (allPosNeutral s)

  ||| One chosen shape, and a position in it
  public export
  AnyShpPos : {cs : List AddCont} -> Any (.Shp) cs -> Type
  AnyShpPos {cs = c :: _} (Here s) = c.PosSet s
  AnyShpPos (There ss) = AnyShpPos ss

  public export
  anyShpPosPlus : {cs : List AddCont} ->
    (s : Any (.Shp) cs) -> AnyShpPos s -> AnyShpPos s -> AnyShpPos s
  anyShpPosPlus {cs = c :: _} (Here s) l r = c.Plus s l r
  anyShpPosPlus {cs = _ :: _} (There ss) l r = anyShpPosPlus ss l r

  public export
  anyShpPosNeutral : {cs : List AddCont} ->
    (s : Any (.Shp) cs) -> AnyShpPos s
  anyShpPosNeutral {cs = c :: _} (Here s) = c.Zero s
  anyShpPosNeutral {cs = _ :: _} (There ss) = anyShpPosNeutral ss

  public export
  anyShpPosComMonoid : {cs : List AddCont} ->
    (s : Any (.Shp) cs) -> ComMonoid (AnyShpPos s)
  anyShpPosComMonoid s = MkComMonoid (anyShpPosPlus s) (anyShpPosNeutral s)

||| Same, for vectors
namespace Vect
  public export
  shapes : {cs : Vect n AddCont} -> All (.Shp) cs -> Vect n (c : AddCont ** c.Shp)
  shapes [] = []
  shapes {cs = c :: _} (s :: ss) = (c ** s) :: shapes ss

  namespace AllShp
    public export
    AllPos : {cs : Vect n AddCont} -> All (.Shp) cs -> Type
    AllPos ss = All (\cs => cs.fst.PosSet cs.snd) (shapes ss)

    public export
    head : {0 cs : Vect n AddCont} -> {0 ss : All (.Shp) cs} ->
      AllPos {cs = c :: cs} (s :: ss) -> c.PosSet s
    head (p :: _) = p

    public export
    tail : {0 cs : Vect n AddCont} -> {0 ss : All (.Shp) cs} ->
      AllPos {cs = c :: cs} (s :: ss) -> AllPos {cs} ss
    tail (_ :: ps) = ps

    public export
    allPosPlus : {cs : Vect n AddCont} ->
      (s : All (.Shp) cs) ->
      AllPos s -> AllPos s -> AllPos s
    allPosPlus [] [] [] = []
    allPosPlus {cs = c :: _} (s :: ss) (l :: ls) (r :: rs)
      = plus (UMon c s) l r :: allPosPlus ss ls rs

    public export
    allPosNeutral : {cs : Vect n AddCont} ->
      (s : All (.Shp) cs) ->
      AllPos s
    allPosNeutral {cs = []} [] = []
    allPosNeutral {cs = c :: _} (s :: ss)
      = neutral (UMon c s) :: allPosNeutral ss

    public export
    allPosComMonoid : {cs : Vect n AddCont} ->
      (s : All (.Shp) cs) -> ComMonoid (AllPos s)
    allPosComMonoid s = MkComMonoid (allPosPlus s) (allPosNeutral s)

  public export
  AnyShpPos : {cs : Vect n AddCont} -> Any (.Shp) cs -> Type
  AnyShpPos {cs = c :: _} (Here s) = c.PosSet s
  AnyShpPos (There ss) = AnyShpPos ss

  public export
  anyShpPosPlus : {cs : Vect n AddCont} ->
    (s : Any (.Shp) cs) -> AnyShpPos s -> AnyShpPos s -> AnyShpPos s
  anyShpPosPlus {cs = c :: _} (Here s) l r = c.Plus s l r
  anyShpPosPlus {cs = _ :: _} (There ss) l r = anyShpPosPlus ss l r

  public export
  anyShpPosNeutral : {cs : Vect n AddCont} ->
    (s : Any (.Shp) cs) -> AnyShpPos s
  anyShpPosNeutral {cs = c :: _} (Here s) = c.Zero s
  anyShpPosNeutral {cs = _ :: _} (There ss) = anyShpPosNeutral ss

  public export
  anyShpPosComMonoid : {cs : Vect n AddCont} ->
    (s : Any (.Shp) cs) -> ComMonoid (AnyShpPos s)
  anyShpPosComMonoid s = MkComMonoid (anyShpPosPlus s) (anyShpPosNeutral s)