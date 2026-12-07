-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwasawaBound.real_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:51:23.093271+00:00
-- url     : https://prove2.me/submissions/607a83db-4e1e-44f1-bc82-2c42037d6e47

import Mathlib
import Definitions.hex_16.hex_d7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_TTRANS
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_ef.hex_41.Def_GroundTheory_AutomorphicForms_GL2Classical_GrowthReduction
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_ee.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdelicNormVecMulLeMul
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwasawaBound
open Matrix GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
namespace GlobalTheory.CompanionTheory.IwasawaBound
theorem _root_.solution {B t m A : ℝ} (hB : 1 ≤ B) (ht : 0 < t) (hm1 : B⁻¹ ≤ m) (hm2 : m ≤ B)
    (hA : t = A * m ^ 2) :
    (B ^ 2 * max 1 (max t t⁻¹))⁻¹ ≤ A ∧ A ≤ B ^ 2 * max 1 (max t t⁻¹) ∧
      (B ^ 2 * max 1 (max t t⁻¹))⁻¹ ≤ m ∧ m ≤ B ^ 2 * max 1 (max t t⁻¹) ∧
      1 ≤ B ^ 2 * max 1 (max t t⁻¹) := by
  set T := max 1 (max t t⁻¹) with hT
  have hB0 : 0 < B := by linarith
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT0 : 0 < T := by linarith
  have htT : t ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have htT' : t⁻¹ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hm0 : 0 < m := lt_of_lt_of_le (inv_pos.2 hB0) hm1
  have hBB : B ≤ B ^ 2 := by nlinarith
  have hC : B ≤ B ^ 2 * T := by nlinarith [sq_nonneg B]
  have hC1 : 1 ≤ B ^ 2 * T := hB.trans hC
  have hC0 : 0 < B ^ 2 * T := by linarith
  have hmB : 1 ≤ B * m := by
    have := mul_le_mul_of_nonneg_left hm1 hB0.le
    rwa [mul_inv_cancel₀ hB0.ne'] at this
  have hAe : A = t / m ^ 2 := by
    field_simp
    linarith
  have hinvm : (m ^ 2)⁻¹ ≤ B ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have : (1 : ℝ) ≤ (B * m) ^ 2 := one_le_pow₀ hmB
    nlinarith
  have hm2' : m ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hm0.le hm2 2
  refine ⟨?_, ?_, ?_, hm2.trans hC, hC1⟩
  · rw [inv_le_comm₀ hC0 (by rw [hAe]; positivity), hAe, inv_div, div_eq_mul_inv]
    exact mul_le_mul hm2' htT' (inv_pos.2 ht).le (by positivity)
  · rw [hAe, div_eq_mul_inv, mul_comm]
    exact mul_le_mul hinvm htT ht.le (by positivity)
  · calc (B ^ 2 * T)⁻¹ ≤ B⁻¹ := inv_anti₀ hB0 hC
      _ ≤ m := hm1
end GlobalTheory.CompanionTheory.IwasawaBound
