-- Prove2me | solution 1 for RamanujanPetersson.EtSpecial.spMap_bijective_of_lisseAt_closedPoint
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T14:38:40.04293+00:00
-- url     : https://prove2.me/submissions/80761109-7dda-4ac3-ba41-49c0f434858f

import Mathlib
import Definitions.hex_2e.hex_3f.Def_RPLib_FX_EtArithB1_009

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSpecial

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
    (Λ : Type) [CommRing Λ] (F : EtSh Λ (Spec (CommRingCat.of A))) (hF : LisseAt Λ F t) :
    Function.Bijective (spMap k A t ht F).hom := by
  exact RamanujanPetersson.EtSpecial.spMap_bijective k A t ht hF
