module Data.Container.Base.Quantifiers

import Data.Vect
import Data.List.Quantifiers
import Data.Vect.Quantifiers

import Data.Container.Base.Object.Definition

{-------------------------------------------------------------------------------
Quantifiers over a list and vector of containers.
The predicate for a container's shape are its positions
The options are `All`/`Any` on shapes and on positions separately, but in total 
there are three valid combinations, as `AnyAll`=`AnyAny`.
That overlap is called `AnyShpPos` below
-------------------------------------------------------------------------------}

namespace List
  ||| The chosen shapes, paired with their containers
  public export
  shapes : {cs : List Cont} -> All Shp cs -> List (c : Cont ** c.Shp)
  shapes [] = []
  shapes {cs = c :: _} (s :: ss) = (c ** s) :: shapes ss

  namespace AllShp
    ||| A position in every container, at its chosen shape
    public export
    AllPos : {cs : List Cont} -> All Shp cs -> Type
    AllPos ss = All (\cs => cs.fst.Pos cs.snd) (shapes ss)

    public export
    head : {0 cs : List Cont} -> {0 ss : All Shp cs} ->
      AllPos {cs = c :: cs} (s :: ss) -> c.Pos s
    head (p :: _) = p

    public export
    tail : {0 cs : List Cont} -> {0 ss : All Shp cs} ->
      AllPos {cs = c :: cs} (s :: ss) -> AllPos {cs} ss
    tail (_ :: ps) = ps

    ||| A position in one of the containers, at its chosen shape
    public export
    AnyPos : {cs : List Cont} -> All Shp cs -> Type
    AnyPos ss = Any (\cs => cs.fst.Pos cs.snd) (shapes ss)

  ||| One chosen shape, and a position in it
  public export
  AnyShpPos : {cs : List Cont} -> Any Shp cs -> Type
  AnyShpPos {cs = c :: _} (Here s) = c.Pos s
  AnyShpPos (There ss) = AnyShpPos ss

||| Same, for vectors
namespace Vect
  public export
  shapes : {cs : Vect n Cont} -> All Shp cs -> Vect n (c : Cont ** c.Shp)
  shapes [] = []
  shapes {cs = c :: _} (s :: ss) = (c ** s) :: shapes ss

  namespace AllShp
    public export
    AllPos : {cs : Vect n Cont} -> All Shp cs -> Type
    AllPos ss = All (\cs => cs.fst.Pos cs.snd) (shapes ss)

    public export
    head : {0 cs : Vect n Cont} -> {0 ss : All Shp cs} ->
      AllPos {cs = c :: cs} (s :: ss) -> c.Pos s
    head (p :: _) = p

    public export
    tail : {0 cs : Vect n Cont} -> {0 ss : All Shp cs} ->
      AllPos {cs = c :: cs} (s :: ss) -> AllPos {cs} ss
    tail (_ :: ps) = ps

    public export
    AnyPos : {cs : Vect n Cont} -> All Shp cs -> Type
    AnyPos ss = Any (\cs => cs.fst.Pos cs.snd) (shapes ss)

  public export
  AnyShpPos : {cs : Vect n Cont} -> Any Shp cs -> Type
  AnyShpPos {cs = c :: _} (Here s) = c.Pos s
  AnyShpPos (There ss) = AnyShpPos ss