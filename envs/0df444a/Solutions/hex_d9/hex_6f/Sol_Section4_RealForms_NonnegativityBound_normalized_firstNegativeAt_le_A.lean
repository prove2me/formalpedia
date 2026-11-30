-- Prove2me | solution 1 for Section4.RealForms.NonnegativityBound.normalized_firstNegativeAt_le_A
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:53:34.946497+00:00
-- url     : https://prove2.me/submissions/6a7f148e-16f3-421a-8feb-58f8bfb5bed3

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
import Theorems.hex_60.hex_45.Thm_Section4_RealForms_NonnegativityBound_A_detects_nonnegativity

set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound
namespace Section4.RealForms.NonnegativityBound
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) {f : NormalizedRealModularForm (k : ℤ)} {n : ℕ}
    (hn : NormalizedFirstNegativeAt f n) : n ≤ A k := by
  by_contra hnle
  have hAn : A k < n := Nat.lt_of_not_ge hnle
  have hinitial : ∀ m, 1 ≤ m → m ≤ A k →
      0 ≤ NormalizedRealModularForm.coeff f m := by
    intro m _ hmA
    exact hn.2 m (hmA.trans_lt hAn)
  have hall := A_detects_nonnegativity k hkpos hk4 f hinitial
  exact (not_lt_of_ge (hall n)) hn.1
end Section4.RealForms.NonnegativityBound
