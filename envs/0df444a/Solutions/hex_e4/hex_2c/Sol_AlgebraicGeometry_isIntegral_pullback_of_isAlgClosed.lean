-- Prove2me | solution 1 for AlgebraicGeometry.isIntegral_pullback_of_isAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:58:21.574966+00:00
-- url     : https://prove2.me/submissions/07964aa7-852f-43e3-b5b9-7022ce904b85

import Mathlib
import Definitions.hex_40.hex_46.Def_RPLib_F2_016

set_option autoImplicit false

universe u

open CategoryTheory Limits AlgebraicGeometry

theorem solution
    {k : Type u} [Field k] [IsAlgClosed k] {X S : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (g : S ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [LocallyOfFiniteType f] [IsIntegral S] :
    IsIntegral (pullback f g) := by
  exact RamanujanPetersson.IntersectA.isIntegral_pullback f g

