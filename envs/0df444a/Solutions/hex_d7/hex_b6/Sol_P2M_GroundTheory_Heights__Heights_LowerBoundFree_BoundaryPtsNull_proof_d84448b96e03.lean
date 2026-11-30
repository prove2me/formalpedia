-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_BoundaryPtsNull_proof_d84448b96e03
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:05:57.21331+00:00
-- url     : https://prove2.me/submissions/f0e0e5c5-671a-4f25-abeb-27340f34622d

import Mathlib
import Definitions.hex_1f.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBoundaryPtsNull
import Definitions.hex_9e.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBoundaryPtsNull
import Theorems.hex_32.hex_02.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_segre_torusSmul_ba07a898f217
import Theorems.hex_e5.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_volume_coord_hyperplane_d3133bb66bdc
import Theorems.hex_c0.hex_46.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_differentiable_segre_a35c5fbbf476
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace BoundaryPtsNull
theorem _root_.solution : BoundaryPtsNull.Statement := by
  intro II T _ _ K _ ι _ Ω _ _ E _ _ D Ψ _
  classical
  let F : Fin D.nCharts → (Fin D.n → ℂ) → Fin D.n → ℂ := fun a t j =>
    Ψ (segre ((D.chart a).γ t)) j.succ / Ψ (segre ((D.chart a).γ t)) 0
  let s : Fin D.nCharts → Fin D.n → Set (Fin D.n → ℂ) := fun a i =>
    {t | ‖t‖ < 1 ∧ t i = 0 ∧ Ψ (segre ((D.chart a).γ t)) 0 ≠ 0}
  refine measure_mono_null (t := ⋃ a, ⋃ i, F a '' s a i) ?_
    (measure_iUnion_null fun a => measure_iUnion_null fun i => ?_)
  · rintro y ⟨z, hz, hzB, hΨ⟩
    obtain ⟨a, t, ht, c, hc, rfl⟩ := D.chart_cover z hz
    have hγB : (D.chart a).γ t ∈ D.Bd := by
      have := D.bd_torus _ hzB (fun k => (c k)⁻¹) (fun k => inv_ne_zero (hc k))
      convert this using 1
      funext p
      simp only [torusSmul]
      rw [inv_mul_cancel_left₀ (hc _)]
    have ht1 : ‖t‖ < 1 := by linarith
    obtain ⟨i, -, hi⟩ := ((D.chart a).boundary t (mem_ball_zero_iff.2 ht1)).1 hγB
    rw [segre_torusSmul, map_smul] at hΨ
    have h0 := congrFun hΨ 0
    simp only [Pi.smul_apply, smul_eq_mul, Fin.cons_zero] at h0
    have hv0 : Ψ (segre ((D.chart a).γ t)) 0 ≠ 0 := fun h => by simp [h] at h0
    refine Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨i, t, ⟨ht1, hi, hv0⟩, ?_⟩⟩
    funext j
    have hj := congrFun hΨ j.succ
    simp only [Pi.smul_apply, smul_eq_mul, Fin.cons_succ] at hj
    show Ψ (segre ((D.chart a).γ t)) j.succ / Ψ (segre ((D.chart a).γ t)) 0 = y j
    rw [div_eq_iff hv0, ← hj]
    linear_combination (-(Ψ (segre ((D.chart a).γ t)) j.succ)) * h0
  · refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_
      (measure_mono_null (fun t ht => ht.2.1) (volume_coord_hyperplane i))
    intro t ht
    have hγ : DifferentiableAt ℂ (D.chart a).γ t :=
      ((D.chart a).analytic t (mem_ball_zero_iff.2 ht.1)).differentiableAt
    have hS : DifferentiableAt ℂ (fun t => segre ((D.chart a).γ t)) t := by
      have := differentiable_segre.differentiableAt.comp t hγ
      exact this
    have hG : DifferentiableAt ℂ (fun t => Ψ (segre ((D.chart a).γ t))) t := by
      have := (LinearMap.toContinuousLinearMap Ψ).differentiableAt.comp t hS
      exact this
    have hF : DifferentiableAt ℂ (F a) t := by
      refine differentiableAt_pi.2 fun j => ?_
      have hn : DifferentiableAt ℂ (fun t => Ψ (segre ((D.chart a).γ t)) j.succ) t :=
        differentiableAt_pi.1 hG j.succ
      have hd : DifferentiableAt ℂ (fun t => Ψ (segre ((D.chart a).γ t)) 0) t :=
        differentiableAt_pi.1 hG 0
      show DifferentiableAt ℂ
        (fun t => Ψ (segre ((D.chart a).γ t)) j.succ / Ψ (segre ((D.chart a).γ t)) 0) t
      simp only [div_eq_mul_inv]
      exact hn.mul (hd.inv ht.2.2)
    exact (hF.restrictScalars ℝ).differentiableWithinAt
end BoundaryPtsNull
end GroundTheory.Heights₂.Heights.LowerBoundFree
