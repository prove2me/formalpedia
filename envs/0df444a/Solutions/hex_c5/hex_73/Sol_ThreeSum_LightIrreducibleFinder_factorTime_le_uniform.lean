-- Prove2me | solution 1 for ThreeSum.LightIrreducibleFinder.factorTime_le_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:40:43.892194+00:00
-- url     : https://prove2.me/submissions/faf0a68e-69bf-440a-9491-0aa0f1fa5288

import Definitions.hex_a4.hex_19.Def_Submission_ThreeSum_LightIrreducibleFinder
import Definitions.hex_fc.hex_7b.Def_Submission_ThreeSum_LightIrreducibleBudget
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
import Theorems.hex_3b.hex_ee.Thm_ThreeSum_LayerCounts_mem_edgeSet
import Theorems.hex_56.hex_53.Thm_ThreeSum_LayerCounts_mem_vertices
import Theorems.hex_80.hex_cf.Thm_ThreeSum_LightIrreducibleFinder_program_length
import Theorems.hex_bf.hex_62.Thm_ThreeSum_LightPolynomialCoefficient_raw_zero
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.HashFamily.hashMap_apply
attribute [local simp] ThreeSum.LayerCounts.mem_edgeSet
attribute [local simp] ThreeSum.LayerCounts.mem_vertices
attribute [local simp] ThreeSum.LightIrreducibleFinder.program_length
attribute [local simp] ThreeSum.LightPolynomialCoefficient.raw_zero
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero



set_option autoImplicit false
open ThreeSum ThreeSum.LightIrreducibleFinder
open Light
set_option maxHeartbeats 3000000
namespace ThreeSum.LightIrreducibleFinder
theorem _root_.solution (C : LightExtensionFactorPredicate.Layout) (q e : ℕ)
    (hp : 1 ≤ C.p) (he : e ≤ C.dim) (hq : C.p^C.dim=q) :
    factorTime C q e ≤ uniformFactorTime C.dim C.p q := by
  have hpe : C.p^e ≤ q := by rw [←hq]; exact Nat.pow_le_pow_right hp he
  have hpr : C.p^(C.dim-e) ≤ q := by rw [←hq]; exact Nat.pow_le_pow_right hp (Nat.sub_le _ _)
  have hA : LightCoefficientDecode.time (2*C.dim) (q+C.p^e) ≤
      LightCoefficientDecode.time (2*C.dim) (2*q) := by
    unfold LightCoefficientDecode.time LightRadixDigit.time
    gcongr <;> omega
  have hR : LightCoefficientDecode.time (2*C.dim) (q+C.p^(C.dim-e)) ≤
      LightCoefficientDecode.time (2*C.dim) (2*q) := by
    unfold LightCoefficientDecode.time LightRadixDigit.time
    gcongr <;> omega
  have hCheck : LightPolynomialProductCheck.time (e+1) C.p (2*C.dim) ≤
      LightPolynomialProductCheck.time (C.dim+1) C.p (2*C.dim) := by
    unfold LightPolynomialProductCheck.time LightPolynomialCoefficient.reducedTime LightPolynomialCoefficient.time
    gcongr
  unfold factorTime uniformFactorTime LightExtensionFactorPredicate.time LightExtensionFactorCheck.time atDegree
  dsimp only
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  omega
end ThreeSum.LightIrreducibleFinder
