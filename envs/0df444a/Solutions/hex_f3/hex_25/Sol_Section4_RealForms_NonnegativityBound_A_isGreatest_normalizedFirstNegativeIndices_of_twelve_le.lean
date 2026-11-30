-- Prove2me | solution 1 for Section4.RealForms.NonnegativityBound.A_isGreatest_normalizedFirstNegativeIndices_of_twelve_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:16:40.598253+00:00
-- url     : https://prove2.me/submissions/d2b0fc2e-3dfb-4fb1-a415-43d515a2f02b

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
import Theorems.hex_a7.hex_c1.Thm_Section4_RealForms_NonnegativityBound_hasNegativeNormalizedForm_of_twelve_le
import Theorems.hex_cc.hex_44.Thm_Section4_RealForms_NonnegativityBound_A_isGreatest_normalizedFirstNegativeIndices

set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound
namespace Section4.RealForms.NonnegativityBound
theorem _root_.solution (k : ℕ)
    (hkpos : 0 < k) (hk4 : k % 4 = 0) (hk12 : 12 ≤ k) :
    IsGreatest (normalizedFirstNegativeIndices k) (A k) :=
  A_isGreatest_normalizedFirstNegativeIndices k hkpos hk4
    (hasNegativeNormalizedForm_of_twelve_le k hkpos hk4 hk12)
end Section4.RealForms.NonnegativityBound
