-- Prove2me | solution 1 for Section4.RealForms.NonnegativityBound.A_isGreatest_normalizedFirstNegativeIndices
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:09:10.53588+00:00
-- url     : https://prove2.me/submissions/d4a1da5b-3bdd-4a73-9ee8-2969c27c4bcf

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
import Theorems.hex_d9.hex_6f.Thm_Section4_RealForms_NonnegativityBound_normalized_firstNegativeAt_le_A
import Theorems.hex_23.hex_98.Thm_Section4_RealForms_NonnegativityBound_exists_normalized_firstNegativeAt_A

set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound
namespace Section4.RealForms.NonnegativityBound
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (hnontrivial : HasNegativeNormalizedForm k) :
    IsGreatest (normalizedFirstNegativeIndices k) (A k) := by
  constructor
  · exact exists_normalized_firstNegativeAt_A k hkpos hk4 hnontrivial
  · rintro n ⟨f, hn⟩
    exact normalized_firstNegativeAt_le_A k hkpos hk4 hn
end Section4.RealForms.NonnegativityBound
