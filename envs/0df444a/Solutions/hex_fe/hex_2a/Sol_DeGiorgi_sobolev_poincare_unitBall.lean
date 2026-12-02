-- Prove2me | solution 1 for DeGiorgi.sobolev_poincare_unitBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:33:41.213703+00:00
-- url     : https://prove2.me/submissions/eb39f267-becb-4492-8b0a-4b447aec55d9

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_f3.hex_4f.Def_DeGiorgi_BallExtensionEstimates
import Definitions.hex_80.hex_0f.Def_DeGiorgi_LpFunctionToolkit
import Definitions.hex_87.hex_4f.Def_DeGiorgi_SobolevPoincare
import Theorems.hex_ce.hex_63.Thm_DeGiorgi_memW1pWitness_sub_const_unitBall_weakGrad
import Theorems.hex_84.hex_84.Thm_DeGiorgi_eLpNorm_const_average_le
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_12.hex_f6.Thm_DeGiorgi_MemW01p_memW1p
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
import Theorems.hex_85.hex_01.Thm_DeGiorgi_MemW1pWitness_ae_eq_p
import Theorems.hex_30.hex_c9.Thm_DeGiorgi_MemW1pWitness_memW1p
import Theorems.hex_0e.hex_97.Thm_DeGiorgi_exists_smooth_W1p_approx_on_unitBall
import Theorems.hex_a1.hex_44.Thm_DeGiorgi_exists_unitBall_W1p_extension
import Theorems.hex_ca.hex_20.Thm_DeGiorgi_lintegral_rpow_norm_eq_eLpNorm_pow
import Theorems.hex_98.hex_20.Thm_DeGiorgi_memW01p_of_memW1p_of_tsupport_subset
import Theorems.hex_cc.hex_af.Thm_DeGiorgi_norm_fderiv_eq_norm_partials_local
import Theorems.hex_2d.hex_11.Thm_DeGiorgi_poincare_smooth_unitBall
import Theorems.hex_f7.hex_bf.Thm_DeGiorgi_sobolev_of_memW01p_univ

section
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
private lemma euclidean_norm_le_sum_norms (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ ∑ i : Fin d, ‖v i‖ := by
  let _ := (inferInstance : NeZero d)
  rw [EuclideanSpace.norm_eq]
  let nv : Fin d → ℝ := fun i => ‖v i‖
  have hnv : ∀ i, 0 ≤ nv i := fun i => norm_nonneg (v i)
  show √(∑ i : Fin d, nv i ^ 2) ≤ ∑ i : Fin d, nv i
  calc √(∑ i : Fin d, nv i ^ 2)
      ≤ √((∑ i : Fin d, nv i) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [sq, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun j _ => hnv j) (Finset.mem_univ i)) (hnv i)
    _ = |∑ i : Fin d, nv i| := Real.sqrt_sq_eq_abs _
    _ = ∑ i : Fin d, nv i :=
        abs_of_nonneg (Finset.sum_nonneg fun i _ => hnv i)
set_option maxHeartbeats 3200000 in
/-- Poincare inequality for `W^{1,p}` witnesses on the unit ball.
Proved by density of smooth functions + `ge_of_tendsto`. -/
private theorem poincare_unitBall_W1p
    {p : ℝ} (hp : 1 < p)
    {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) :
    eLpNorm (fun x => u x - ⨍ y in Metric.ball (0 : E) 1, u y ∂volume)
      (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) ≤
    ENNReal.ofReal (C_poinc_val d) *
      eLpNorm (fun x => ‖hw.weakGrad x‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : E) 1)) := by
  -- === Setup ===
  let B := Metric.ball (0 : E) 1
  let μ := volume.restrict B
  let pp := ENNReal.ofReal p
  let C := ENNReal.ofReal (C_poinc_val d)
  have hp_pos : (0 : ℝ) < p := by linarith
  have hpp : (1 : ℝ≥0∞) ≤ pp := by
    simp only [pp]; rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hp)
  have hpp_top : pp ≠ ⊤ := ENNReal.ofReal_ne_top
  haveI hμ_fin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top.lt_top⟩
  -- Measurability helpers
  have hu_aesm : AEStronglyMeasurable u μ := hw.memLp.aestronglyMeasurable
  have hG_comp_aesm : ∀ i : Fin d, AEStronglyMeasurable (fun x => hw.weakGrad x i) μ :=
    fun i => (hw.weakGrad_component_memLp i).aestronglyMeasurable
  -- === Trivial case: RHS = ⊤ ===
  by_cases h_top : C * eLpNorm (fun x => ‖hw.weakGrad x‖) pp μ = ⊤
  · exact le_top.trans_eq h_top.symm
  -- === Smooth approximation ===
  obtain ⟨ψ, hψ_smooth, _, hψ_fn, hψ_grad⟩ :=
    exists_smooth_W1p_approx_on_unitBall (d := d) hp hw
  -- Smooth function measurability on μ
  have hψn_aesm : ∀ n, AEStronglyMeasurable (ψ n) μ :=
    fun n => (hψ_smooth n).continuous.aestronglyMeasurable.restrict
  have h_comp_aesm : ∀ n i, AEStronglyMeasurable
      (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i) μ :=
    fun n i =>
      (((hψ_smooth n).continuous_fderiv
        (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
        continuous_const).aestronglyMeasurable.restrict.sub (hG_comp_aesm i)
  -- === Smooth Poincaré for each n ===
  have h_poinc : ∀ n,
      eLpNorm (fun x => ψ n x - ⨍ y in B, ψ n y ∂volume) pp μ ≤
        C * eLpNorm (fun x => ‖fderiv ℝ (ψ n) x‖) pp μ :=
    fun n => poincare_smooth_unitBall (d := d) (le_of_lt hp) (hψ_smooth n)
  -- === Gradient error → 0 ===
  -- Pointwise: ‖ ‖fderiv ψ_n x‖ - ‖hw.weakGrad x‖ ‖ ≤ ∑ᵢ ‖∂ᵢψ_n(x) - gᵢ(x)‖
  -- by norm_fderiv_eq_norm_partials_local + reverse triangle + euclidean_norm_le_sum_norms
  -- Then Minkowski (Finset induction on eLpNorm_add_le) gives the eLpNorm bound.
  have h_grad_err : ∀ n,
      eLpNorm (fun x => ‖fderiv ℝ (ψ n) x‖ - ‖hw.weakGrad x‖) pp μ ≤
        ∑ i : Fin d, eLpNorm
          (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
          pp μ := by
    intro n
    -- Pointwise: ‖ ‖fderiv ψ_n x‖ - ‖G x‖ ‖ ≤ ∑ᵢ ‖∂ᵢψ_n(x) - gᵢ(x)‖
    have h_ptwise : ∀ x : E, ‖‖fderiv ℝ (ψ n) x‖ - ‖hw.weakGrad x‖‖ ≤
        ∑ i : Fin d,
          ‖(fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i‖ := by
      intro x
      let vn : E := WithLp.toLp 2
        (fun i => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1))
      calc ‖‖fderiv ℝ (ψ n) x‖ - ‖hw.weakGrad x‖‖
          = |‖vn‖ - ‖hw.weakGrad x‖| := by
            rw [Real.norm_eq_abs, norm_fderiv_eq_norm_partials_local (d := d)]
        _ ≤ ‖vn - hw.weakGrad x‖ := abs_norm_sub_norm_le vn (hw.weakGrad x)
        _ ≤ ∑ i : Fin d, ‖(vn - hw.weakGrad x) i‖ :=
            euclidean_norm_le_sum_norms (d := d) _
        _ = ∑ i : Fin d,
              ‖(fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) -
                hw.weakGrad x i‖ := by
            simp [vn]
    -- eLpNorm monotonicity: lift pointwise bound
    have h_mono : eLpNorm (fun x => ‖fderiv ℝ (ψ n) x‖ - ‖hw.weakGrad x‖) pp μ ≤
        eLpNorm (fun x => ∑ i : Fin d,
          ‖(fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i‖) pp μ :=
      eLpNorm_mono fun x => (h_ptwise x).trans_eq
        (Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)).symm
    -- Minkowski: eLpNorm of sum ≤ sum of eLpNorms
    have h_mink : eLpNorm (fun x => ∑ i : Fin d,
        ‖(fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i‖) pp μ ≤
        ∑ i : Fin d, eLpNorm (fun x =>
          ‖(fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i‖) pp μ := by
      have h_eq : (fun x => ∑ i : Fin d,
          ‖(fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i‖) =
          ∑ i : Fin d, (fun x =>
            ‖(fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i‖) := by
        ext x; simp [Finset.sum_apply]
      rw [h_eq]
      exact eLpNorm_sum_le (fun i _ => (h_comp_aesm n i).norm) hpp
    calc eLpNorm (fun x => ‖fderiv ℝ (ψ n) x‖ - ‖hw.weakGrad x‖) pp μ
        ≤ _ := h_mono
      _ ≤ _ := h_mink
      _ = ∑ i : Fin d, eLpNorm
            (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) -
              hw.weakGrad x i) pp μ := by
          congr 1; ext i; exact eLpNorm_norm _
  -- Sum of component errors → 0
  have h_grad_err_tendsto : Tendsto
      (fun n => ∑ i : Fin d, eLpNorm
        (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
        pp μ)
      atTop (nhds 0) := by
    rw [show (0 : ℝ≥0∞) = ∑ _ : Fin d, (0 : ℝ≥0∞) from by simp]
    exact tendsto_finset_sum _ fun i _ => hψ_grad i
  -- === eLpNorm(‖fderiv ψ_n‖) ≤ eLpNorm(‖G‖) + grad_err ===
  have hG_norm_aesm : AEStronglyMeasurable (fun x => ‖hw.weakGrad x‖) μ := by
    -- Follow the pattern from aestronglyMeasurable_euclidean_of_components_local
    have h_ofLp : AEMeasurable (fun x => (WithLp.ofLp (hw.weakGrad x) : Fin d → ℝ)) μ :=
      aemeasurable_pi_iff.mpr fun i => by simpa using (hG_comp_aesm i).aemeasurable
    have h_toLp_meas : Measurable (fun x : Fin d → ℝ => WithLp.toLp 2 x) := by
      simpa using (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable
    have h_id : (fun x => WithLp.toLp 2 (WithLp.ofLp (hw.weakGrad x))) = hw.weakGrad := by
      funext x; simp
    exact ((h_toLp_meas.comp_aemeasurable h_ofLp).aestronglyMeasurable.congr
      (EventuallyEq.of_eq h_id)).norm
  have h_fderiv_le : ∀ n,
      eLpNorm (fun x => ‖fderiv ℝ (ψ n) x‖) pp μ ≤
      eLpNorm (fun x => ‖hw.weakGrad x‖) pp μ +
        ∑ i : Fin d, eLpNorm
          (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
          pp μ := by
    intro n
    have hfn_aesm : AEStronglyMeasurable
        (fun x => ‖fderiv ℝ (ψ n) x‖ - ‖hw.weakGrad x‖) μ := by
      exact ((((hψ_smooth n).continuous_fderiv
        (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).norm).aestronglyMeasurable.restrict.sub
        hG_norm_aesm)
    calc eLpNorm (fun x => ‖fderiv ℝ (ψ n) x‖) pp μ
        = eLpNorm ((fun x => ‖hw.weakGrad x‖) +
            (fun x => ‖fderiv ℝ (ψ n) x‖ - ‖hw.weakGrad x‖)) pp μ := by
          congr 1; ext x; simp [add_sub_cancel]
      _ ≤ eLpNorm (fun x => ‖hw.weakGrad x‖) pp μ +
            eLpNorm (fun x => ‖fderiv ℝ (ψ n) x‖ - ‖hw.weakGrad x‖) pp μ :=
          eLpNorm_add_le hG_norm_aesm hfn_aesm hpp
      _ ≤ _ := by gcongr; exact h_grad_err n
  -- === Integrability ===
  have hu_int : Integrable u μ :=
    hw.memLp.integrable (by
      rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hp))
  have hψ_int : ∀ n, Integrable (ψ n) μ :=
    fun n => ((hψ_smooth n).continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E) 1)).mono_set ball_subset_closedBall
  -- === Mean convergence ===
  have h_mean_le : ∀ n,
      eLpNorm (fun _ : E => ⨍ x in B, (ψ n x - u x) ∂volume) pp μ ≤
        eLpNorm (fun x => ψ n x - u x) pp μ := by
    intro n
    exact eLpNorm_const_average_le hpp hpp_top ((hψ_int n).sub hu_int)
  have h_mean_tendsto : Tendsto
      (fun n => eLpNorm
        (fun _ : E => ⨍ x in B, (ψ n x - u x) ∂volume) pp μ)
      atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hψ_fn
      (Eventually.of_forall fun _ => bot_le)
      (Eventually.of_forall h_mean_le)
  -- === Triangle inequality for each n ===
  -- u - ⨍u = -(ψ_n-u) + (ψ_n-⨍ψ_n) + ⨍(ψ_n-u)
  -- eLpNorm(u-⨍u) ≤ eLpNorm(ψ_n-u) + C*eLpNorm(‖fderiv ψ_n‖) + eLpNorm(⨍(ψ_n-u))
  --                ≤ eLpNorm(ψ_n-u) + C*(eLpNorm(‖G‖) + grad_err) + eLpNorm(⨍(ψ_n-u))
  have h_bound : ∀ n,
      eLpNorm (fun x => u x - ⨍ y in B, u y ∂volume) pp μ ≤
        C * eLpNorm (fun x => ‖hw.weakGrad x‖) pp μ +
        (eLpNorm (fun x => ψ n x - u x) pp μ +
         eLpNorm (fun _ : E =>
           ⨍ x in B, (ψ n x - u x) ∂volume) pp μ +
         C * ∑ i : Fin d, eLpNorm
           (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) -
             hw.weakGrad x i) pp μ) := by
    intro n
    -- Decompose: u - ⨍u =ᵃᵉ -(ψ_n-u) + (ψ_n-⨍ψ_n) + ⨍(ψ_n-u)
    have heq : (fun x => u x - ⨍ y in B, u y ∂volume) =ᵐ[μ]
        (fun x => -(ψ n x - u x) + (ψ n x - ⨍ y in B, ψ n y ∂volume) +
          (⨍ y in B, (ψ n y - u y) ∂volume)) := by
      have h_avg_sub : ⨍ y in B, (ψ n y - u y) ∂volume =
          ⨍ y in B, ψ n y ∂volume - ⨍ y in B, u y ∂volume := by
        show ⨍ y, (ψ n y - u y) ∂μ = ⨍ y, ψ n y ∂μ - ⨍ y, u y ∂μ
        simp only [average_eq, integral_sub (hψ_int n) hu_int, smul_sub]
      filter_upwards with x
      linarith [h_avg_sub]
    calc eLpNorm (fun x => u x - ⨍ y in B, u y ∂volume) pp μ
        = eLpNorm (fun x => -(ψ n x - u x) +
            (ψ n x - ⨍ y in B, ψ n y ∂volume) +
            ⨍ y in B, (ψ n y - u y) ∂volume) pp μ :=
          eLpNorm_congr_ae heq
      _ ≤ eLpNorm (fun x => -(ψ n x - u x) +
              (ψ n x - ⨍ y in B, ψ n y ∂volume)) pp μ +
            eLpNorm (fun _ : E =>
              (⨍ y in B, (ψ n y - u y) ∂volume : ℝ)) pp μ :=
          eLpNorm_add_le
            (((hψn_aesm n).sub hu_aesm).neg.add
              ((hψn_aesm n).sub aestronglyMeasurable_const))
            aestronglyMeasurable_const hpp
      _ ≤ (eLpNorm (fun x => -(ψ n x - u x)) pp μ +
              eLpNorm (fun x => ψ n x - ⨍ y in B, ψ n y ∂volume) pp μ) +
            eLpNorm (fun _ : E =>
              (⨍ y in B, (ψ n y - u y) ∂volume : ℝ)) pp μ := by
          gcongr
          exact eLpNorm_add_le ((hψn_aesm n).sub hu_aesm).neg
            ((hψn_aesm n).sub aestronglyMeasurable_const) hpp
      _ = eLpNorm (fun x => ψ n x - u x) pp μ +
            eLpNorm (fun x => ψ n x - ⨍ y in B, ψ n y ∂volume) pp μ +
            eLpNorm (fun _ : E =>
              (⨍ x in B, (ψ n x - u x) ∂volume : ℝ)) pp μ := by
          congr 1; congr 1
          exact eLpNorm_congr_norm_ae (ae_of_all _ fun x => norm_neg _)
      _ ≤ eLpNorm (fun x => ψ n x - u x) pp μ +
            C * eLpNorm (fun x => ‖fderiv ℝ (ψ n) x‖) pp μ +
            eLpNorm (fun _ : E =>
              (⨍ x in B, (ψ n x - u x) ∂volume : ℝ)) pp μ := by
          gcongr; exact h_poinc n
      _ ≤ eLpNorm (fun x => ψ n x - u x) pp μ +
            C * (eLpNorm (fun x => ‖hw.weakGrad x‖) pp μ +
              ∑ i : Fin d, eLpNorm
                (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) -
                  hw.weakGrad x i) pp μ) +
            eLpNorm (fun _ : E =>
              (⨍ x in B, (ψ n x - u x) ∂volume : ℝ)) pp μ := by
          gcongr; exact h_fderiv_le n
      _ = _ := by rw [mul_add]; simp only [add_assoc, add_comm, add_left_comm]
  -- === Error → 0 ===
  have h_err_tendsto : Tendsto (fun n =>
      eLpNorm (fun x => ψ n x - u x) pp μ +
      eLpNorm (fun _ : E => ⨍ x in B, (ψ n x - u x) ∂volume) pp μ +
      C * ∑ i : Fin d, eLpNorm
        (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) -
          hw.weakGrad x i) pp μ)
      atTop (nhds 0) := by
    have h1 : Tendsto (fun n =>
        eLpNorm (fun x => ψ n x - u x) pp μ +
        eLpNorm (fun _ : E => ⨍ x in B, (ψ n x - u x) ∂volume) pp μ)
        atTop (nhds (0 + 0)) := hψ_fn.add h_mean_tendsto
    rw [add_zero] at h1
    have h2 : Tendsto (fun n =>
        C * ∑ i : Fin d, eLpNorm
          (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i) pp μ)
        atTop (nhds (C * 0)) :=
      ENNReal.Tendsto.const_mul h_grad_err_tendsto (Or.inr (by simp [C]))
    rw [mul_zero] at h2
    have h3 := h1.add h2
    rwa [add_zero] at h3
  -- === Conclude via ge_of_tendsto ===
  have h_rhs : Tendsto (fun n =>
      C * eLpNorm (fun x => ‖hw.weakGrad x‖) pp μ +
      (eLpNorm (fun x => ψ n x - u x) pp μ +
       eLpNorm (fun _ : E => ⨍ x in B, (ψ n x - u x) ∂volume) pp μ +
       C * ∑ i : Fin d, eLpNorm
         (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i) pp μ))
      atTop (nhds (C * eLpNorm (fun x => ‖hw.weakGrad x‖) pp μ + 0)) :=
    tendsto_const_nhds.add h_err_tendsto
  rw [add_zero] at h_rhs
  exact ge_of_tendsto h_rhs (Eventually.of_forall h_bound)
private theorem extension_gradient_eLpNorm_bound
    {p : ℝ} (hp : 1 < p)
    {v : E → ℝ}
    (hwv : MemW1pWitness (ENNReal.ofReal p) v (Metric.ball (0 : E) 1))
    {hwExt : MemW1pWitness (ENNReal.ofReal p) (unitBallExtension (d := d) v) Set.univ}
    (hgrad_bound :
      (∫⁻ x, (ENNReal.ofReal ‖hwExt.weakGrad x‖) ^ p ∂volume)
        ≤ (∫⁻ x in Metric.ball (0 : E) 1,
              (ENNReal.ofReal ‖hwv.weakGrad x‖) ^ p ∂volume) +
          C_unitBallExtensionGrad d p *
            (∫⁻ x in Metric.ball (0 : E) 1,
                (ENNReal.ofReal |v x|) ^ p ∂volume +
             ∫⁻ x in Metric.ball (0 : E) 1,
                (ENNReal.ofReal ‖hwv.weakGrad x‖) ^ p ∂volume))
    (hv_poincare :
      eLpNorm v (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) ≤
        ENNReal.ofReal (C_poinc_val d) *
          eLpNorm (fun x => ‖hwv.weakGrad x‖) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball (0 : E) 1))) :
    eLpNorm (fun x => ‖hwExt.weakGrad x‖) (ENNReal.ofReal p) volume ≤
    C_extensionGrad d p *
      eLpNorm (fun x => ‖hwv.weakGrad x‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : E) 1)) := by
  let B := Metric.ball (0 : E) 1
  let μ := volume.restrict B
  let pp := ENNReal.ofReal p
  let Cp := ENNReal.ofReal (C_poinc_val d)
  let Ce := C_unitBallExtensionGrad d p
  let Gext := eLpNorm (fun x => ‖hwExt.weakGrad x‖) pp volume
  let Gv := eLpNorm (fun x => ‖hwv.weakGrad x‖) pp μ
  let Fv := eLpNorm v pp μ
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ℝ) ≤ p := le_of_lt hp
  have h_abs_eq : ∀ x, ENNReal.ofReal |v x| = ENNReal.ofReal ‖v x‖ :=
    fun x => by rw [Real.norm_eq_abs]
  have hpow : Gext ^ p ≤ Gv ^ p + Ce * (Fv ^ p + Gv ^ p) := by
    have hGext_eq : Gext ^ p = ∫⁻ x, (ENNReal.ofReal ‖hwExt.weakGrad x‖) ^ p ∂volume := by
      show eLpNorm (fun x => ‖hwExt.weakGrad x‖) pp volume ^ p = _
      rw [eLpNorm_norm, ← lintegral_rpow_norm_eq_eLpNorm_pow hp0]
    have hGv_eq : Gv ^ p = ∫⁻ x in B, (ENNReal.ofReal ‖hwv.weakGrad x‖) ^ p ∂volume := by
      show eLpNorm (fun x => ‖hwv.weakGrad x‖) pp μ ^ p = _
      rw [eLpNorm_norm, ← lintegral_rpow_norm_eq_eLpNorm_pow hp0]
    have hFv_eq : Fv ^ p = ∫⁻ x in B, (ENNReal.ofReal |v x|) ^ p ∂volume := by
      show eLpNorm v pp μ ^ p = _
      have : (fun x => (ENNReal.ofReal ‖v x‖) ^ p) = (fun x => (ENNReal.ofReal |v x|) ^ p) :=
        funext fun x => by rw [Real.norm_eq_abs]
      rw [← lintegral_rpow_norm_eq_eLpNorm_pow hp0, this]
    rw [hGext_eq, hGv_eq, hFv_eq]
    exact hgrad_bound
  have hFvp : Fv ^ p ≤ Cp ^ p * Gv ^ p :=
    calc Fv ^ p ≤ (Cp * Gv) ^ p :=
          ENNReal.rpow_le_rpow (show Fv ≤ Cp * Gv from hv_poincare) hp0.le
      _ = Cp ^ p * Gv ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp0.le
  have hpow2 : Gext ^ p ≤ (1 + Ce * (Cp ^ p + 1)) * Gv ^ p := by
    calc Gext ^ p ≤ Gv ^ p + Ce * (Fv ^ p + Gv ^ p) := hpow
      _ ≤ Gv ^ p + Ce * (Cp ^ p * Gv ^ p + Gv ^ p) := by gcongr
      _ = (1 + Ce * (Cp ^ p + 1)) * Gv ^ p := by ring
  have hCe1 : 1 ≤ Ce := by
    show 1 ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (2 : ℝ≥0∞) ^ (p - 1)
    calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) :=
            (ENNReal.one_le_ofReal).mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
      _ ≤ _ := le_mul_of_one_le_right (by positivity)
            (ENNReal.one_le_rpow (by norm_num : (1:ℝ≥0∞) ≤ 2) (by linarith : 0 < p - 1))
  have hK : 1 + Ce * (Cp ^ p + 1) ≤ (C_extensionGrad d p) ^ p := by
    show 1 + Ce * (Cp ^ p + 1) ≤ (1 + Ce * (Cp + 1)) ^ p
    have hCep : Ce ≤ Ce ^ p := by
      conv_lhs => rw [show Ce = Ce ^ (1 : ℝ) from (ENNReal.rpow_one Ce).symm]
      exact ENNReal.rpow_le_rpow_of_exponent_le hCe1 hp1
    have h_cp1 : Cp ^ p + 1 ≤ (Cp + 1) ^ p := by
      simpa [ENNReal.one_rpow] using ENNReal.add_rpow_le_rpow_add Cp 1 hp1
    have h_add : 1 + (Ce * (Cp + 1)) ^ p ≤ (1 + Ce * (Cp + 1)) ^ p := by
      simpa [ENNReal.one_rpow] using
        ENNReal.add_rpow_le_rpow_add 1 (Ce * (Cp + 1)) hp1
    calc 1 + Ce * (Cp ^ p + 1)
        ≤ 1 + Ce ^ p * (Cp + 1) ^ p := by gcongr
      _ = 1 + (Ce * (Cp + 1)) ^ p := by
          congr 1; exact (ENNReal.mul_rpow_of_nonneg _ _ hp0.le).symm
      _ ≤ (1 + Ce * (Cp + 1)) ^ p := h_add
  calc Gext ≤ C_extensionGrad d p * Gv :=
        (ENNReal.rpow_le_rpow_iff hp0).mp (calc
          Gext ^ p ≤ (1 + Ce * (Cp ^ p + 1)) * Gv ^ p := hpow2
          _ ≤ (C_extensionGrad d p) ^ p * Gv ^ p := by gcongr
          _ = (C_extensionGrad d p * Gv) ^ p :=
              (ENNReal.mul_rpow_of_nonneg _ _ hp0.le).symm)
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {p : ℝ} (hp : 1 < p) (hpd : p < (d : ℝ))
    {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) :
    eLpNorm (fun x => u x - ⨍ y in Metric.ball (0 : E) 1, u y ∂volume)
      (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p)))
      (volume.restrict (Metric.ball (0 : E) 1)) ≤
    C_sobolevPoincare d p *
      eLpNorm (fun x => ‖hw.weakGrad x‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : E) 1)) := by
  let B := Metric.ball (0 : E) 1
  let ubar := ⨍ y in B, u y ∂volume
  let v : E → ℝ := fun x => u x - ubar
  let pstar := ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))
  let hwv := memW1pWitness_sub_const_unitBall (d := d) hp hw ubar
  have hwv_grad : hwv.weakGrad = hw.weakGrad :=
    memW1pWitness_sub_const_unitBall_weakGrad hp hw ubar
  obtain ⟨hwExt, hcpt, hagree, _hfun_bound, hgrad_bound⟩ :=
    exists_unitBall_W1p_extension (d := d) hp hwv
  have hW01 : MemW01p (ENNReal.ofReal p) (unitBallExtension (d := d) v) Set.univ :=
    memW01p_of_memW1p_of_tsupport_subset isOpen_univ hp hwExt.memW1p hcpt
      (Set.subset_univ _)
  obtain ⟨hwSob, hSob⟩ := sobolev_of_memW01p_univ (d := d) (le_of_lt hp) hpd hW01
  have hae_grad : hwSob.weakGrad =ᵐ[volume] hwExt.weakGrad := by
    have h := MemW1pWitness.ae_eq_p (d := d) isOpen_univ (show 1 ≤ p from le_of_lt hp)
      hwSob hwExt
    simpa [Measure.restrict_univ] using h
  have hSob' :
      eLpNorm (unitBallExtension (d := d) v) pstar volume ≤
        ENNReal.ofReal (C_gns d p) *
          eLpNorm (fun x => ‖hwExt.weakGrad x‖) (ENNReal.ofReal p) volume := by
    calc
      eLpNorm (unitBallExtension (d := d) v) pstar volume
          ≤ ENNReal.ofReal (C_gns d p) *
              eLpNorm (fun x => ‖hwSob.weakGrad x‖) (ENNReal.ofReal p) volume := hSob
      _ = ENNReal.ofReal (C_gns d p) *
            eLpNorm (fun x => ‖hwExt.weakGrad x‖) (ENNReal.ofReal p) volume := by
          congr 1
          exact eLpNorm_congr_ae (hae_grad.fun_comp (‖·‖))
  have hrestrict :
      eLpNorm v pstar (volume.restrict B) ≤
        eLpNorm (unitBallExtension (d := d) v) pstar volume := by
    calc
      eLpNorm v pstar (volume.restrict B)
          = eLpNorm (unitBallExtension (d := d) v) pstar (volume.restrict B) := by
            apply eLpNorm_congr_ae
            have : ∀ᵐ x ∂(volume.restrict B), v x = unitBallExtension (d := d) v x := by
              filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
              exact (hagree x hx).symm
            exact this
      _ ≤ eLpNorm (unitBallExtension (d := d) v) pstar volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
  have hv_poinc_raw :
      eLpNorm (fun x => u x - ⨍ y in B, u y ∂volume) (ENNReal.ofReal p)
        (volume.restrict B) ≤
      ENNReal.ofReal (C_poinc_val d) *
        eLpNorm (fun x => ‖hw.weakGrad x‖) (ENNReal.ofReal p)
          (volume.restrict B) :=
    poincare_unitBall_W1p (d := d) hp hw
  have hv_poinc :
      eLpNorm v (ENNReal.ofReal p) (volume.restrict B) ≤
        ENNReal.ofReal (C_poinc_val d) *
          eLpNorm (fun x => ‖hwv.weakGrad x‖) (ENNReal.ofReal p)
            (volume.restrict B) := by
    rw [hwv_grad]
    exact hv_poinc_raw
  have hgrad_absorb :
      eLpNorm (fun x => ‖hwExt.weakGrad x‖) (ENNReal.ofReal p) volume ≤
        C_extensionGrad d p *
          eLpNorm (fun x => ‖hwv.weakGrad x‖) (ENNReal.ofReal p)
            (volume.restrict B) :=
    extension_gradient_eLpNorm_bound (d := d) hp hwv hgrad_bound hv_poinc
  have hwv_grad_eq : (fun x => ‖hwv.weakGrad x‖) = (fun x => ‖hw.weakGrad x‖) := by
    ext x
    rw [hwv_grad]
  calc
    eLpNorm v pstar (volume.restrict B)
        ≤ eLpNorm (unitBallExtension (d := d) v) pstar volume := hrestrict
    _ ≤ ENNReal.ofReal (C_gns d p) *
          eLpNorm (fun x => ‖hwExt.weakGrad x‖) (ENNReal.ofReal p) volume := hSob'
    _ ≤ ENNReal.ofReal (C_gns d p) *
          (C_extensionGrad d p *
            eLpNorm (fun x => ‖hwv.weakGrad x‖) (ENNReal.ofReal p)
              (volume.restrict B)) := by
          gcongr
    _ = ENNReal.ofReal (C_gns d p) * C_extensionGrad d p *
          eLpNorm (fun x => ‖hwv.weakGrad x‖) (ENNReal.ofReal p)
            (volume.restrict B) := by
          rw [mul_assoc]
    _ = C_sobolevPoincare d p *
          eLpNorm (fun x => ‖hwv.weakGrad x‖) (ENNReal.ofReal p)
            (volume.restrict B) := by
          rfl
    _ = C_sobolevPoincare d p *
          eLpNorm (fun x => ‖hw.weakGrad x‖) (ENNReal.ofReal p)
            (volume.restrict B) := by
          rw [hwv_grad_eq]
end DeGiorgi
