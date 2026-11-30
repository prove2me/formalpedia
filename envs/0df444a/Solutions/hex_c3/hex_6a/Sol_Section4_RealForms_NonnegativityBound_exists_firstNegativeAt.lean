-- Prove2me | solution 1 for Section4.RealForms.NonnegativityBound.exists_firstNegativeAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:43:41.416993+00:00
-- url     : https://prove2.me/submissions/f7052f8a-7b3c-4f16-83cf-e7a5ac6d21fc

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound

set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound
namespace Section4.RealForms.NonnegativityBound
theorem _root_.solution {k : ℤ} (f : RealModularForm k)
    (hnegative : ∃ n, RealModularForm.coeff f n < 0) :
    ∃ n, FirstNegativeAt f n := by
  let n := Nat.find hnegative
  refine ⟨n, Nat.find_spec hnegative, ?_⟩
  intro m hmn
  exact le_of_not_gt (Nat.find_min hnegative hmn)
end Section4.RealForms.NonnegativityBound
