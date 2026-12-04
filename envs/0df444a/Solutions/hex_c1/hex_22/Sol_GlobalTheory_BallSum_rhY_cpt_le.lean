-- Prove2me | solution 1 for GlobalTheory.BallSum.rhY_cpt_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:44:34.250297+00:00
-- url     : https://prove2.me/submissions/ad1792ed-9daa-4ffd-a601-e3193a8b1259

import Mathlib
import Definitions.hex_55.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KronHolPsiStatementHolds
import Definitions.hex_50.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfI
import Definitions.hex_88.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumExpPotentialUniformBound
import Definitions.hex_b4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoinConvBdd
import Definitions.hex_df.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurableSetSatFrames
import Definitions.hex_ed.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNearOneMatrixNormBoundsStatement
import Definitions.hex_76.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramChartSubFormEntryLeStatement
import Definitions.hex_d7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumKernelBallMeasureLeIntegral
import Theorems.hex_07.hex_0f.Thm_GlobalTheory_BallSum_norm_lminor_Gw_ge
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_50.hex_b0.Thm_GlobalTheory_T_det_near_one_matrix_norm_bounds
import Theorems.hex_b6.hex_5b.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_Mq_cpt__b80e492a86ff
import Theorems.hex_90.hex_ad.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_norm_dmin_orth__46eaac73583b
import Theorems.hex_ca.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_Mq_isUpq
import Theorems.hex_e0.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_det_lowerBlock_eq_conj_minor
import Theorems.hex_d7.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_det_split
import Theorems.hex_63.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_dmin_cpt_orth
import Theorems.hex_fb.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_pert_entry
import Theorems.hex_70.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_sumBd_weight
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.BallSum
open ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.BallSum
theorem _root_.solution (X : Data E r) {x0 x : Frame X.Ψ r} (hx0 : IsOrth X x0) (hx : IsOrth X x)
    (hr : 0 < r) (w : V (nd X)) (hw : ‖w‖ ≤ 1 / (100 * (r : ℝ) ^ 2)) :
    rhY X x0 (cpt X x w) ≤ rhY X x0 x + X.Ψ.card * (3 * r * Real.log 2) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrw : 100 * (r : ℝ) ^ 2 * ‖w‖ ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hw; linarith
  have hp : (X.p0 : ℝ) ≤ r := by exact_mod_cast X.p0_le
  have hw3 : 3 * (r : ℝ) * ‖w‖ ≤ 1 / 2 := by nlinarith [norm_nonneg w]
  have hterm : ∀ τ : X.Ψ, -(Real.log ‖dmin X.Gm (cpt X x w) τ (i0 X)‖ -
      2 * Real.log ‖lminor (gM X x0 (cpt X x w) τ) (i0 X)‖) ≤
        -(Real.log ‖dmin X.Gm x τ (i0 X)‖ - 2 * Real.log ‖lminor (gM X x0 x τ) (i0 X)‖) +
          3 * r * Real.log 2 := by
    intro τ
    have hd1 : ‖dmin X.Gm x τ (i0 X)‖ = 1 := norm_dmin_orth' X hx τ _
    have hA : -Real.log ‖dmin X.Gm (cpt X x w) τ (i0 X)‖ ≤ r * Real.log 2 := by
      rw [dmin_cpt_orth X hx]
      have h1 := norm_lminor_Gw_ge X w τ hw3
      have h2 : Real.log ((1 / 2 : ℝ) ^ r) ≤ Real.log ‖lminor (Gw X w τ) (i0 X)‖ :=
        Real.log_le_log (by positivity) h1
      rw [Real.log_pow, one_div, Real.log_inv] at h2
      linarith
    have hM22 := (sumBd_weight (Mq_isUpq X hx0 hx τ)).1
    have hnorm : ∀ y, ‖lminor (gM X x0 y τ) (i0 X)‖ = ‖(Mq X x0 y τ).toBlocks₂₂.det‖ := fun y => by
      rw [det_lowerBlock_eq_conj_minor, Complex.norm_conj]; rfl
    have hPP := GlobalTheory.T.det_near_one_matrix_norm_bounds X.p0 (((Mq X x0 x τ).toBlocks₂₂)⁻¹ * (Mq X x0 x τ).toBlocks₂₁ *
        (Nw X w τ).toBlocks₁₂ + (Nw X w τ).toBlocks₂₂) (((r : ℝ) + 1) * ‖w‖)
        (fun i j => pert_entry X hx0 hx w τ i j) (by nlinarith [norm_nonneg w])
    have hP := hPP.2
    have h0 : 0 < ‖(((Mq X x0 x τ).toBlocks₂₂)⁻¹ * (Mq X x0 x τ).toBlocks₂₁ *
        (Nw X w τ).toBlocks₁₂ + (Nw X w τ).toBlocks₂₂).det‖ := lt_of_lt_of_le (by positivity) hPP.1
    have hpos : 0 < ‖(Mq X x0 x τ).toBlocks₂₂.det‖ := norm_pos_iff.2 hM22
    have hB : Real.log ‖lminor (gM X x0 (cpt X x w) τ) (i0 X)‖ ≤
        Real.log ‖lminor (gM X x0 x τ) (i0 X)‖ + r * Real.log 2 := by
      rw [hnorm, hnorm, Mq_cpt', det_split _ _ hM22, norm_mul]
      rw [Real.log_mul hpos.ne' h0.ne']
      have h2 : Real.log ‖(((Mq X x0 x τ).toBlocks₂₂)⁻¹ * (Mq X x0 x τ).toBlocks₂₁ *
          (Nw X w τ).toBlocks₁₂ + (Nw X w τ).toBlocks₂₂).det‖ ≤ X.p0 * Real.log 2 := by
        rw [← Real.log_pow]; exact Real.log_le_log h0 hP
      have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith
    rw [hd1, Real.log_one]
    linarith
  unfold rhY
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  calc ∑ τ, -(Real.log ‖dmin X.Gm (cpt X x w) τ (i0 X)‖ - 2 * Real.log ‖lminor (gM X x0 (cpt X x w) τ) (i0 X)‖)
      ≤ ∑ τ : X.Ψ, (-(Real.log ‖dmin X.Gm x τ (i0 X)‖ - 2 * Real.log ‖lminor (gM X x0 x τ) (i0 X)‖) +
          3 * r * Real.log 2) := Finset.sum_le_sum fun τ _ => hterm τ
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
end GlobalTheory.BallSum
