-- Prove2me | solution 1 for Section4.RealForms.NonnegativityBound.normalized_firstNegativeAt_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:43:12.105814+00:00
-- url     : https://prove2.me/submissions/76d1ea1d-6511-472c-ba30-691dbbe391bc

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
theorem _root_.solution {k : ℤ} {f : NormalizedRealModularForm k} {n : ℕ}
    (hn : NormalizedFirstNegativeAt f n) : 0 < n := by
  by_contra hn0
  have : n = 0 := Nat.eq_zero_of_not_pos hn0
  subst n
  have hf0 : RealModularForm.coeff f.1 0 = 1 := f.property
  change RealModularForm.coeff f.1 0 < 0 ∧ _ at hn
  rw [hf0] at hn
  norm_num at hn
end Section4.RealForms.NonnegativityBound
