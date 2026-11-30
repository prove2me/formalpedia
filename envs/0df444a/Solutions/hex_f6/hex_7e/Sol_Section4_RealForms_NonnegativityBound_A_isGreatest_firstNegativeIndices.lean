-- Prove2me | solution 1 for Section4.RealForms.NonnegativityBound.A_isGreatest_firstNegativeIndices
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:09:14.362812+00:00
-- url     : https://prove2.me/submissions/7f99f4ab-2748-4c3f-bc1a-826414de0443

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
import Theorems.hex_23.hex_98.Thm_Section4_RealForms_NonnegativityBound_exists_normalized_firstNegativeAt_A
import Theorems.hex_9d.hex_27.Thm_Section4_RealForms_NonnegativityBound_firstNegativeAt_le_A

set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound
namespace Section4.RealForms.NonnegativityBound
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (hnontrivial : HasNegativeNormalizedForm k) :
    IsGreatest (firstNegativeIndices k) (A k) := by
  constructor
  · obtain ⟨f, hf⟩ := exists_normalized_firstNegativeAt_A k hkpos hk4 hnontrivial
    exact ⟨f.1, hf⟩
  · rintro n ⟨f, hn⟩
    exact firstNegativeAt_le_A k hkpos hk4 hn
end Section4.RealForms.NonnegativityBound
