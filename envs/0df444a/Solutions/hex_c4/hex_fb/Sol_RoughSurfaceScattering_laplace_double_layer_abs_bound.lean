-- Prove2me | solution 1 for RoughSurfaceScattering.laplace_double_layer_abs_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T23:28:34.974064+00:00
-- url     : https://prove2.me/submissions/3599e352-62f7-49d3-bae6-9e5c1159a52b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_04.hex_6c.Thm_RoughSurfaceScattering_frontier_hausdorff_finite
import Theorems.hex_d0.hex_24.Thm_RoughSurfaceScattering_outwardNormal_continuousOn
import Theorems.hex_65.hex_f8.Thm_RoughSurfaceScattering_laplace_double_layer_near_bound

open MeasureTheory
open RoughSurfaceScattering

namespace LDB

lemma phi0_eq (x : R2) : (fun y' => Phi 0 x y') =
    fun y' => (((-(1 / (2 * Real.pi))) * Real.log ‖x - y'‖ : ℝ) : ℂ) := by
  funext y'; simp [Phi, Real.log_inv]

lemma lip (x : R2) : LipschitzWith 1 (fun y' : R2 => ‖x - y'‖) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
  rw [sub_sub_sub_cancel_left, norm_sub_rev]

lemma kbound (x y : R2) (hxy : x ≠ y) :
    ‖fderiv ℝ (fun y' => Phi 0 x y') y‖ ≤ 1 / (2 * Real.pi) * ‖x - y‖⁻¹ := by
  have hne : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hxy)
  have hd : DifferentiableAt ℝ (fun y' : R2 => ‖x - y'‖) y :=
    (differentiableAt_id.const_sub x).norm ℝ (sub_ne_zero.2 hxy)
  have h1 : ‖fderiv ℝ (fun y' : R2 => ‖x - y'‖) y‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (lip x) (x₀ := y)
  have hL := (hd.hasFDerivAt.log hne).const_mul (-(1 / (2 * Real.pi)))
  have hC := Complex.ofRealCLM.hasFDerivAt.comp y hL
  rw [phi0_eq]
  have : (fun y' : R2 => (((-(1 / (2 * Real.pi))) * Real.log ‖x - y'‖ : ℝ) : ℂ)) =
      Complex.ofRealCLM ∘ (fun y' => (-(1 / (2 * Real.pi))) * Real.log ‖x - y'‖) := rfl
  rw [this, hC.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [Complex.ofRealCLM_norm, one_mul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_neg, abs_of_pos (by positivity), abs_inv, abs_norm]
  have hp : 0 < 1 / (2 * Real.pi) := by positivity
  have hq : 0 < ‖x - y‖⁻¹ := by positivity
  calc 1 / (2 * Real.pi) * (‖x - y‖⁻¹ * ‖fderiv ℝ (fun y' : R2 => ‖x - y'‖) y‖)
      ≤ 1 / (2 * Real.pi) * (‖x - y‖⁻¹ * 1) := by gcongr
    _ = _ := by ring

lemma contDiffOn_phi0 (x : R2) : ContDiffOn ℝ 1 (fun y' => Phi 0 x y') {y | y ≠ x} := by
  rw [phi0_eq]
  intro y hy
  have hne : x - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
  have h1 : ContDiffAt ℝ 1 (fun y' : R2 => ‖x - y'‖) y :=
    (contDiffAt_norm ℝ hne).comp y (contDiffAt_const.sub contDiffAt_id)
  have h2 := (h1.log (norm_ne_zero_iff.2 hne)).const_smul (-(1 / (2 * Real.pi)))
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y h2).contDiffWithinAt

lemma norm_outwardNormal_le (D : Set R2) (y : R2) : ‖outwardNormal D y‖ ≤ 1 := by
  unfold outwardNormal
  split_ifs with h
  · exact h.choose_spec.1.le
  · simp

end LDB

theorem solution (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (D0 : Set R2) (hD0 : IsC2LambdaDomain lam D0) :
    ∃ K : ℝ, ∀ x ∈ D0,
      Integrable (fun y => ‖fderiv ℝ (fun y' => Phi 0 x y') y (outwardNormal D0 y)‖)
        ((Measure.hausdorffMeasure 1 : Measure R2).restrict (frontier D0)) ∧
      ∫ y, ‖fderiv ℝ (fun y' => Phi 0 x y') y (outwardNormal D0 y)‖
        ∂((Measure.hausdorffMeasure 1 : Measure R2).restrict (frontier D0)) ≤ K := by
  obtain ⟨r0, hr0, K0, hnear⟩ := laplace_double_layer_near_bound lam hlam0 hlam1 D0 hD0
  set ν := (Measure.hausdorffMeasure 1 : Measure R2).restrict (frontier D0) with hν
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 (frontier_hausdorff_finite lam D0 hD0)
  refine ⟨max K0 (1 / (2 * Real.pi) * r0⁻¹ * ν.real Set.univ), fun x hx => ?_⟩
  have hxf : x ∉ frontier D0 := fun h => by
    have := hD0.1.inter_frontier_eq; exact (Set.eq_empty_iff_forall_notMem.1 this) x ⟨hx, h⟩
  -- pointwise bound
  have hpt : ∀ y ∈ frontier D0, ‖fderiv ℝ (fun y' => Phi 0 x y') y (outwardNormal D0 y)‖ ≤
      1 / (2 * Real.pi) * ‖x - y‖⁻¹ := by
    intro y hy
    have hxy : x ≠ y := fun h => hxf (h ▸ hy)
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    refine (mul_le_mul (LDB.kbound x y hxy) (LDB.norm_outwardNormal_le D0 y) (norm_nonneg _)
      (by positivity)).trans (le_of_eq (mul_one _))
  have hdist : ∀ y ∈ frontier D0, Metric.infDist x (frontier D0) ≤ ‖x - y‖ := fun y hy => by
    rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hy
  have hbd : ∀ d > (0 : ℝ), d ≤ Metric.infDist x (frontier D0) →
      ∀ᵐ y ∂ν, ‖‖fderiv ℝ (fun y' => Phi 0 x y') y (outwardNormal D0 y)‖‖ ≤ 1 / (2 * Real.pi) * d⁻¹ := by
    intro d hd hdle
    refine (ae_restrict_iff' isClosed_frontier.measurableSet).2 (Filter.Eventually.of_forall fun y hy => ?_)
    rw [norm_norm]
    refine (hpt y hy).trans ?_
    gcongr
    exact hdle.trans (hdist y hy)
  -- measurability
  have hcont : ContinuousOn (fun y => ‖fderiv ℝ (fun y' => Phi 0 x y') y (outwardNormal D0 y)‖)
      (frontier D0) := by
    have h1 := (LDB.contDiffOn_phi0 x).continuousOn_fderiv_of_isOpen
      (isOpen_ne : IsOpen {y : R2 | y ≠ x}) le_rfl
    have h2 : ContinuousOn (fun y => fderiv ℝ (fun y' => Phi 0 x y') y) (frontier D0) :=
      h1.mono fun y hy => fun h => hxf (h ▸ hy)
    exact (h2.clm_apply (outwardNormal_continuousOn lam D0 hD0)).norm
  have hmeas : AEStronglyMeasurable (fun y => ‖fderiv ℝ (fun y' => Phi 0 x y') y (outwardNormal D0 y)‖) ν :=
    hcont.aestronglyMeasurable isClosed_frontier.measurableSet
  rcases (frontier D0).eq_empty_or_nonempty with he | hne
  · have h0 : ν = 0 := by rw [hν, he, Measure.restrict_empty]
    refine ⟨by rw [h0]; exact integrable_zero_measure, ?_⟩
    rw [h0, integral_zero_measure]
    exact le_trans (by positivity) (le_max_right _ _)
  have hdpos : 0 < Metric.infDist x (frontier D0) :=
    (isClosed_frontier.notMem_iff_infDist_pos hne).1 hxf
  refine ⟨Integrable.of_bound hmeas _ (hbd _ hdpos le_rfl), ?_⟩
  by_cases hfar : Metric.infDist x (frontier D0) < r0
  · exact (hnear x hx hfar).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have := norm_integral_le_of_norm_le_const (hbd r0 hr0 (not_lt.1 hfar))
    exact (Real.le_norm_self _).trans this
