-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_BergmanCompleteProof_subMean_5ca87175ab0c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:31:55.690316+00:00
-- url     : https://prove2.me/submissions/98f2081a-41af-4c3a-994d-1e585afb7020

import Mathlib
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsBergmanComplete
import Definitions.hex_cc.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsTopDensityChart
import Definitions.hex_30.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocUnifAnalytic
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
import Definitions.hex_d0.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPolydiscSubmean
import Definitions.hex_8c.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PBergmanComplete
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_19.hex_24.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionLemma_proof_c553fa34a6aa
import Theorems.hex_62.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_MulTower_Raises_pow_f43fcada5b6c
import Theorems.hex_77.hex_73.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PolydiscSubmean_proof_bde19a2a4272
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.BergmanCompleteProof
variable {D : ℕ} {U : Type} [TopologicalSpace U]
namespace GroundTheory.Heights₂.Heights.EffectiveHS.BergmanCompleteProof
theorem _root_.solution {H : (Fin D → ℂ) → ℂ} {z : Fin D → ℂ} {R : ℝ} (hR : 0 < R)
    (hH : AnalyticOnNhd ℂ H (Metric.closedBall z R)) :
    ENNReal.ofReal (‖H z‖ ^ 2 * (Real.pi * R ^ 2) ^ D) ≤
      ∫⁻ y in Metric.closedBall z R, ENNReal.ofReal (‖H y‖ ^ 2) := by
  have hf : AnalyticOnNhd ℂ (fun w => H (w + z))
      (Metric.closedBall 0 (R / Real.sqrt ((1 : ℕ) : ℝ))) := by
    intro w hw
    have hw' : w + z ∈ Metric.closedBall z R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have h2 : AnalyticAt ℂ (fun w : Fin D → ℂ => w + z) w := analyticAt_id.add analyticAt_const
    exact AnalyticAt.comp (g := H) (f := fun v : Fin D → ℂ => v + z) (x := w) (hH _ hw') h2
  have h := PolydiscSubmean.proof D 1 (fun _ => 0) R (fun w => H (w + z)) one_pos hR
    (fun _ => le_rfl) hf
  have hg : ∏ _j : Fin D, gaussDiscMass 0 R = (Real.pi * R ^ 2) ^ D := by
    simp [gaussDiscMass]
  simp only [Nat.cast_one, Real.sqrt_one, div_one, one_pow, inv_one, mul_one, zero_mul,
    Finset.sum_const_zero, mul_zero, Real.exp_zero, zero_add, hg] at h
  have htr : ∫ w in Metric.closedBall (0 : Fin D → ℂ) R, ‖H (w + z)‖ ^ 2 =
      ∫ y in Metric.closedBall z R, ‖H y‖ ^ 2 := by
    have e : (fun w : Fin D → ℂ => w + z) ⁻¹' Metric.closedBall z R =
        Metric.closedBall 0 R := by
      ext w; simp [dist_eq_norm]
    rw [← e]
    exact (measurePreserving_add_right volume z).setIntegral_preimage_emb
      (Homeomorph.addRight z).measurableEmbedding (fun y => ‖H y‖ ^ 2) _
  rw [htr] at h
  have hint : IntegrableOn (fun y => ‖H y‖ ^ 2) (Metric.closedBall z R) :=
    (hH.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall z R)
  calc ENNReal.ofReal (‖H z‖ ^ 2 * (Real.pi * R ^ 2) ^ D)
      ≤ ENNReal.ofReal (∫ y in Metric.closedBall z R, ‖H y‖ ^ 2) := ENNReal.ofReal_le_ofReal h
    _ = _ := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity)
end GroundTheory.Heights₂.Heights.EffectiveHS.BergmanCompleteProof
