-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_LocUnifAnalyticProof_analyticAt_of_sep_f20461e687ea
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:33:12.280636+00:00
-- url     : https://prove2.me/submissions/d2c7be09-1815-416f-92a0-d049260eba88

import Mathlib
import Definitions.hex_30.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocUnifAnalytic
import Definitions.hex_5d.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PLocUnifAnalytic
import Theorems.hex_6a.hex_58.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_LocUnifAnalyticProof_cauchy_polydisc_3d7ddf488cc0
import Theorems.hex_a3.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_LocUnifAnalyticProof_boxIntegral_apply_fc070ab325d7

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
open Set Filter Topology Complex MeasureTheory Metric
open scoped Real
open GroundTheory.Heights₂.Heights.EffectiveHS.LocUnifAnalyticProof
namespace GroundTheory.Heights₂.Heights.EffectiveHS.LocUnifAnalyticProof
theorem _root_.solution {D : ℕ} (g : (Fin D → ℂ) → ℂ) (c : Fin D → ℂ) {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn g {w | ∀ j, ‖w j - c j‖ ≤ r})
    (hd : ∀ w ∈ {w : Fin D → ℂ | ∀ j, ‖w j - c j‖ ≤ r}, ∀ j,
      DifferentiableAt ℂ (fun t => g (Function.update w j t)) (w j)) :
    AnalyticAt ℂ g c := by
  let ψ : Fin D → C(torusSet c r, ℂ) := fun j => ⟨fun w => (w : Fin D → ℂ) j,
    (continuous_apply j).comp continuous_subtype_val⟩
  let u : Fin D → (Fin D → ℂ) → C(torusSet c r, ℂ) :=
    fun j z => ψ j - algebraMap ℂ C(torusSet c r, ℂ) (z j)
  have hu_apply : ∀ j z (w : torusSet c r), u j z w = (w : Fin D → ℂ) j - z j := by
    intro j z w; simp [u, ψ]
  have hunit : ∀ z : Fin D → ℂ, (∀ j, ‖z j - c j‖ < r) → ∀ j, IsUnit (u j z) := by
    intro z hz j
    rw [ContinuousMap.isUnit_iff_forall_ne_zero]
    intro w h
    rw [hu_apply, sub_eq_zero] at h
    have hw := w.2 j (mem_univ _)
    rw [mem_sphere, dist_eq_norm, h] at hw
    linarith [hz j]
  have hinv_apply : ∀ z : Fin D → ℂ, (∀ j, ‖z j - c j‖ < r) → ∀ j (w : torusSet c r),
      Ring.inverse (u j z) w = ((w : Fin D → ℂ) j - z j)⁻¹ := by
    intro z hz j w
    obtain ⟨U, hU⟩ := hunit z hz j
    rw [← hu_apply, ← hU, Ring.inverse_unit]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← ContinuousMap.mul_apply, Units.inv_mul]
    rfl
  have hcT : ∀ w ∈ torusSet c r, w ∈ {w : Fin D → ℂ | ∀ j, ‖w j - c j‖ ≤ r} := by
    intro w hw j
    have := hw j (mem_univ _)
    rw [mem_sphere, dist_eq_norm] at this
    exact this.le
  let G : C(torusSet c r, ℂ) := ⟨fun w => (∏ j, ((w : Fin D → ℂ) j - c j) * I) * g w, by
    refine Continuous.mul (continuous_finsetProd _ fun j _ =>
      (((continuous_apply j).comp continuous_subtype_val).sub continuous_const).mul
        continuous_const) ?_
    exact hc.comp_continuous continuous_subtype_val fun w => hcT w w.2⟩
  have hc0 : ∀ j, ‖c j - c j‖ < r := fun j => by simpa using hr
  have han : AnalyticAt ℂ (fun z => (2 * π * I)⁻¹ ^ D *
      boxIntegral c hr.le ((∏ j, Ring.inverse (u j z)) * G)) c := by
    refine analyticAt_const.mul (((boxIntegral c hr.le).analyticAt _).comp ?_)
    refine AnalyticAt.mul ?_ analyticAt_const
    refine Finset.analyticAt_fun_prod _ fun j _ => ?_
    obtain ⟨U, hU⟩ := hunit c hc0 j
    have hlin : AnalyticAt ℂ (u j) c := by
      have h2 : AnalyticAt ℂ (fun z : Fin D → ℂ => algebraMap ℂ C(torusSet c r, ℂ) (z j)) c :=
        ((algebraMapCLM ℂ C(torusSet c r, ℂ)).comp
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin D => ℂ) j)).analyticAt c
      exact analyticAt_const.sub h2
    exact (analyticAt_inverse (𝕜 := ℂ) U).comp_of_eq hlin hU.symm
  refine han.congr ?_
  filter_upwards [ball_mem_nhds c hr] with z hz
  have hz' : ∀ j, ‖z j - c j‖ < r := by
    intro j
    rw [mem_ball, dist_eq_norm] at hz
    exact lt_of_le_of_lt (norm_le_pi_norm (z - c) j) hz
  have key := cauchy_polydisc D g c r hc hd z hz'
  have hT : boxIntegral c hr.le ((∏ j, Ring.inverse (u j z)) * G) =
      ∯ w in T(c, fun _ => r), (∏ j, (w j - z j)⁻¹) * g w := by
    rw [boxIntegral_apply, torusIntegral]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only [ContinuousMap.mul_apply, ContinuousMap.prod_apply, hinv_apply z hz', smul_eq_mul]
    simp [G, torusMap]
    ring
  rw [hT, ← key, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ two_pi_I_ne_zero)]
end GroundTheory.Heights₂.Heights.EffectiveHS.LocUnifAnalyticProof
