-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_extNonInt_hyp_972261552e57
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:40:41.037289+00:00
-- url     : https://prove2.me/submissions/958a0abe-9817-4ba7-a97b-3fdbc3e15e74

import Mathlib
import Definitions.hex_af.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_Inhabitants
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
import Definitions.hex_bd.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
import Definitions.hex_bb.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
import Definitions.hex_96.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_InhabitantsExt
import Theorems.hex_5c.hex_28.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_chartIntegral_flat_c0e008d21732
import Theorems.hex_22.hex_82.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_exp_neg_wt_d9f653537470
import Theorems.hex_c2.hex_50.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_lintegral_inv_one_add_sq_sq_lt_top_e38ed989e3dd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open ExtInhabitants
namespace GroundTheory.Heights₂.Heights.EffectiveHS
theorem _root_.solution :
    (∀ k, ContinuousOn (exZdz k ∘ (exEmb.A.chart k).symm) (exEmb.A.chart k).target) ∧
    (∀ k l, ∀ x ∈ (exEmb.A.chart k).source ∩ (exEmb.A.chart l).source,
      exZdz k x = jac exEmb.A k l x * exEmb.L₂.g k l x * exEmb.L.g k l x ^ 3 * exZdz l x) ∧
    chartIntegral exEmb.A (fun k y => ENNReal.ofReal (2 ^ 1 * ‖exZdz k y‖ ^ 2 *
      Real.exp (-exEmb.wt 3 k y) * extFactor 1 1 0 (extEv exZ k y))) < ⊤ ∧ exZdz ≠ 0 := by
  refine ⟨fun k => ?_, fun k l x _ => by simp [exZdz, jac_flat, trivLB], ?_, fun h => ?_⟩
  · exact (continuous_apply 0).continuousOn
  · change chartIntegral (flatAtlas 1) _ < ⊤
    rw [chartIntegral_flat]
    refine lt_of_le_of_lt (lintegral_mono fun y => ?_) (lintegral_inv_one_add_sq_sq_lt_top 2)
    apply ENNReal.ofReal_le_ofReal
    have hev : extEv exZ c0 y = ‖y 0‖ ^ 2 * (1 + ‖y 0‖ ^ 2)⁻¹ := by
      have hs : ∑ i : Fin 1, ‖exZ.s i c0 y‖ ^ 2 = ‖y 0‖ ^ 2 := by
        simp [ZeroDatum.s, exS_apply]
      have he : fsWeight exE c0 y = Real.log (1 + ‖y 0‖ ^ 2) := by
        simp [fsWeight, exE, Fin.sum_univ_two]
      have hr : rSq exZ.c = 1 := by
        simp [rSq, exC, Fin.sum_univ_two]
      unfold extEv
      rw [hs, he, hr, Real.exp_neg, Real.exp_log (by positivity), div_one]
    have hw : Real.exp (-exEmb.wt 3 c0 y) = ((1 + ‖y 0‖ ^ 2) ^ 3)⁻¹ := exp_neg_wt 3 y
    have ha0 : 0 ≤ ‖y 0‖ ^ 2 := by positivity
    simp only [exZdz, hw, hev]
    unfold extFactor
    rw [zero_pow two_ne_zero, add_zero, pow_one]
    generalize ‖y 0‖ ^ 2 = a at ha0 ⊢
    rcases ha0.lt_or_eq with hapos | ha0'
    · have hden : 1 ≤ extDen 1 (a * (1 + a)⁻¹) := by
        have ht1 : a * (1 + a)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
        have hx : 1 ≤ extX 1 (a * (1 + a)⁻¹) := by
          unfold extX
          have : Real.log (a * (1 + a)⁻¹ + 1 ^ 2) ≤ Real.log (1 + 1 ^ 2) :=
            Real.log_le_log (by positivity) (by linarith)
          linarith
        unfold extDen curvEta
        have := Real.log_nonneg hx
        nlinarith
      have hne : (1 + a) ≠ 0 := by positivity
      calc _ = 2 * ((1 + a) ^ 2)⁻¹ / extDen 1 (a * (1 + a)⁻¹) := by field_simp
        _ ≤ _ := div_le_self (by positivity) hden
    · rw [← ha0']
      simp
  · have := congr_fun (congr_fun h c0) (fun _ => 1)
    simp [exZdz] at this
end GroundTheory.Heights₂.Heights.EffectiveHS
