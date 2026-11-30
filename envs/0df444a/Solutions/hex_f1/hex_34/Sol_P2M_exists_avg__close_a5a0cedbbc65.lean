-- Prove2me | solution 1 for P2M_exists_avg__close_a5a0cedbbc65
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:02:48.868135+00:00
-- url     : https://prove2.me/submissions/2c2d2301-340d-4e0c-82dc-7cd4782c1860

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Nat.WithBot
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Theorems.hex_c7.hex_28.Thm_l1pmf_mean_coord
import Theorems.hex_a1.hex_4d.Thm_l1pmf_second_moment_coord

set_option autoImplicit false
open Finset BigOperators Real MeasureTheory ProbabilityTheory
variable {d : ℕ}
theorem _root_.solution (θ : EuclideanSpace ℝ (Fin d)) {R eps : ℝ} (hR : 0 < R)
    (hε : 0 < eps) (hθ : l1norm θ ≤ R) (k : ℕ) (hk : R ^ 2 ≤ (k : ℝ) * eps ^ 2) :
    ∃ f : Fin k → Option (Fin d), dist (avgθ θ R k f) θ ≤ eps := by
  classical
  -- build product measure of k independent samples
  let p := l1pmf θ R hθ
  let μ : Measure (Option (Fin d)) := p.toMeasure
  let ν : Measure (Fin k → Option (Fin d)) := Measure.pi (fun _ : Fin k => μ)
  have hprob : IsProbabilityMeasure ν := by
    infer_instance

  -- expected squared distance bound
  have hbound :
      ∫ ω, dist (avgθ θ R k ω) θ ^ 2 ∂ν ≤ R ^ 2 / (k : ℝ) := by
    -- Express dist² as sum of coordinate squared differences
    have hdist_eq : ∀ ω, dist (avgθ θ R k ω) θ ^ 2 =
        ∑ j, ((avgθ θ R k ω).ofLp j - θ.ofLp j) ^ 2 := by
      intro ω
      rw [PiLp.dist_sq_eq_of_L2]
      congr 1
      ext j
      rw [Real.dist_eq, sq_abs]
    simp_rw [hdist_eq]
    -- Push integral inside sum (finite sum)
    rw [MeasureTheory.integral_finsetSum Finset.univ]
    swap
    · intro j _
      exact Integrable.of_finite
    -- Now bound each coordinate's contribution
    -- The goal is: ∑ j, ∫ ω, ((avgθ θ R k ω).ofLp j - θ.ofLp j) ^ 2 ∂ν ≤ R² / k
    have hcoord_bound : ∀ j : Fin d,
        ∫ ω, ((avgθ θ R k ω).ofLp j - θ.ofLp j) ^ 2 ∂ν ≤ R * ‖θ j‖ / k := by
      intro j
      -- The average at coordinate j: (avgθ θ R k ω).ofLp j = (1/k) * ∑ᵢ (vecθ θ R (ω i)).ofLp j
      have havg_coord : ∀ ω, (avgθ θ R k ω).ofLp j = (k : ℝ)⁻¹ * ∑ i, (vecθ θ R (ω i)).ofLp j := by
        intro ω
        simp only [avgθ, one_div, PiLp.smul_apply, smul_eq_mul]
        congr 1
        simp only [WithLp.ofLp_sum, Finset.sum_apply]
      calc ∫ ω, ((avgθ θ R k ω).ofLp j - θ.ofLp j) ^ 2 ∂ν
          ≤ ∫ ω, ((avgθ θ R k ω).ofLp j - θ.ofLp j) ^ 2 ∂ν := le_refl _
        _ ≤ R * ‖θ j‖ / k := by
            -- Use that for product measure, the variance of sum equals sum of variances
            -- and bound each variance by R * |θ_j| / k
            by_cases hk0 : k = 0
            · -- k = 0 is impossible since R² ≤ k * ε² and R > 0
              exfalso
              simp only [hk0, Nat.cast_zero, zero_mul] at hk
              have : 0 < R ^ 2 := sq_pos_of_pos hR
              linarith
            · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
              have h2mom := l1pmf_second_moment_coord θ hR hθ j
              have hmean := l1pmf_mean_coord θ hR hθ j
              have hsingle_var : ∫ o, ((vecθ θ R o).ofLp j - θ.ofLp j)^2 ∂μ ≤ R * ‖θ j‖ := by
                -- E[(X - θ_j)²] = E[X²] - 2θ_j·E[X] + θ_j² = E[X²] - θ_j²
                -- = R*|θ_j| - θ_j² ≤ R*|θ_j| (since θ_j² ≥ 0)
                have hexp_sq : ∫ o, ((vecθ θ R o).ofLp j)^2 ∂μ = R * ‖θ j‖ := h2mom
                have hexp : ∫ o, (vecθ θ R o).ofLp j ∂μ = θ.ofLp j := hmean
                -- Use E[(X-μ)²] = E[X²] - μ²
                have hvariance : ∫ o, ((vecθ θ R o).ofLp j - θ.ofLp j)^2 ∂μ =
                    ∫ o, ((vecθ θ R o).ofLp j)^2 ∂μ - (θ.ofLp j)^2 := by
                  calc ∫ o, ((vecθ θ R o).ofLp j - θ.ofLp j)^2 ∂μ
                      = ∫ o, ((vecθ θ R o).ofLp j)^2 - 2 * θ.ofLp j * (vecθ θ R o).ofLp j +
                          (θ.ofLp j)^2 ∂μ := by
                        congr 1; ext o; ring
                    _ = ∫ o, ((vecθ θ R o).ofLp j)^2 ∂μ -
                        2 * θ.ofLp j * ∫ o, (vecθ θ R o).ofLp j ∂μ +
                        ∫ o, (θ.ofLp j)^2 ∂μ := by
                        rw [MeasureTheory.integral_add]
                        rw [MeasureTheory.integral_sub]
                        rw [MeasureTheory.integral_const_mul]
                        all_goals exact Integrable.of_finite
                    _ = ∫ o, ((vecθ θ R o).ofLp j)^2 ∂μ -
                        2 * θ.ofLp j * θ.ofLp j + (θ.ofLp j)^2 := by
                        rw [hexp]
                        rw [MeasureTheory.integral_const]
                        -- μ = PMF.toMeasure, which is a probability measure
                        have hμprob : MeasureTheory.IsProbabilityMeasure μ := by
                          simp only [μ]
                          infer_instance
                        simp only [smul_eq_mul]
                        -- μ.real Set.univ = (μ Set.univ).toReal = 1.toReal = 1
                        have huniv : μ.real Set.univ = 1 := by
                          unfold Measure.real
                          rw [hμprob.measure_univ]
                          rfl
                        rw [huniv, one_mul]
                    _ = ∫ o, ((vecθ θ R o).ofLp j)^2 ∂μ - (θ.ofLp j)^2 := by ring
                rw [hvariance, hexp_sq]
                have hsq_nonneg : 0 ≤ (θ.ofLp j)^2 := sq_nonneg _
                linarith
              calc ∫ ω, ((avgθ θ R k ω).ofLp j - θ.ofLp j) ^ 2 ∂ν
                  ≤ (k : ℝ)⁻¹ * (∫ o, ((vecθ θ R o).ofLp j - θ.ofLp j)^2 ∂μ) := by
                    -- Define centered random variable
                    let Y := fun i (ω : Fin k → Option (Fin d)) => (vecθ θ R (ω i)).ofLp j - θ.ofLp j
                    have havg_Y : ∀ ω, (avgθ θ R k ω).ofLp j - θ.ofLp j = (↑k)⁻¹ * ∑ i, Y i ω := by
                      intro ω
                      rw [havg_coord]
                      simp only [Y]
                      have hsum_eq : ∑ x : Fin k, ((vecθ θ R (ω x)).ofLp j - θ.ofLp j) =
                          ∑ x : Fin k, (vecθ θ R (ω x)).ofLp j - ∑ _x : Fin k, θ.ofLp j := by
                        rw [Finset.sum_sub_distrib]
                      rw [hsum_eq]
                      have hconst : ∑ _x : Fin k, θ.ofLp j = k * θ.ofLp j := by
                        simp only [Finset.sum_const, Finset.card_fin]
                        rw [nsmul_eq_mul]
                      rw [hconst]
                      have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
                      field_simp
                    simp_rw [havg_Y]
                    have hsq_factor : ∀ ω, ((↑k)⁻¹ * ∑ i, Y i ω) ^ 2 = (↑k)⁻¹ ^ 2 * (∑ i, Y i ω) ^ 2 := by intro ω; ring
                    simp_rw [hsq_factor]
                    rw [integral_const_mul]
                    have hexpand_sq : ∀ ω, (∑ i, Y i ω) ^ 2 = ∑ i, ∑ l, Y i ω * Y l ω := by intro ω; rw [sq, Finset.sum_mul_sum]
                    simp_rw [hexpand_sq]
                    rw [integral_finsetSum]; swap; · intro i _; exact Integrable.of_finite
                    simp_rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
                    -- Establish independence of Y_i under ν using iIndepFun_pi
                    have hindep : ProbabilityTheory.iIndepFun (fun i (ω : Fin k → Option (Fin d)) => Y i ω) ν := by
                      simp only [Y]
                      have hμprob : ∀ _ : Fin k, IsProbabilityMeasure μ := fun _ => by simp only [μ]; infer_instance
                      -- First establish that coordinate projections are iIndepFun
                      let f : (i : Fin k) → Option (Fin d) → Option (Fin d) := fun _ => id
                      have hf_meas : ∀ i, AEMeasurable (f i) μ := fun _ => measurable_id.aemeasurable
                      have hid := @ProbabilityTheory.iIndepFun_pi (Fin k) _ (fun _ => Option (Fin d)) _
                        (fun _ => μ) hμprob (fun _ => Option (Fin d)) _ f hf_meas
                      simp only [f, id_eq] at hid
                      -- Now compose with the centering function
                      let g : (i : Fin k) → Option (Fin d) → ℝ := fun _ o => (vecθ θ R o).ofLp j - θ.ofLp j
                      have hg_meas : ∀ i, Measurable (g i) := fun _ => measurable_of_countable _
                      have hcomp := hid.comp g hg_meas
                      simp only [g] at hcomp
                      exact hcomp
                    -- Show each Y_i has mean 0
                    have hY_mean_zero : ∀ i, ∫ ω, Y i ω ∂ν = 0 := by
                      intro i; simp only [Y]
                      have hmeas : AEStronglyMeasurable (fun o : Option (Fin d) => (vecθ θ R o).ofLp j - θ.ofLp j) μ := by
                        exact Measurable.aestronglyMeasurable (measurable_of_countable _)
                      have heq := MeasureTheory.integral_comp_eval (μ := fun _ : Fin k => μ) (i := i) hmeas
                      simp only [μ, ν] at heq ⊢; rw [heq, integral_sub (Integrable.of_finite) (Integrable.of_finite), hmean, integral_const]
                      have hμprob : IsProbabilityMeasure ((l1pmf θ R hθ).toMeasure) := by infer_instance
                      unfold Measure.real
                      rw [hμprob.measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, sub_self]
                    -- Cross terms (i ≠ l) vanish due to independence and zero mean
                    have hcross : ∀ i l, i ≠ l → ∫ ω, Y i ω * Y l ω ∂ν = 0 := by
                      intro i l hil; have hpair := hindep.indepFun hil
                      have hmeas_i : AEStronglyMeasurable (Y i) ν := Measurable.aestronglyMeasurable (measurable_of_countable _)
                      have hmeas_l : AEStronglyMeasurable (Y l) ν := Measurable.aestronglyMeasurable (measurable_of_countable _)
                      rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hpair hmeas_i hmeas_l, hY_mean_zero i, hY_mean_zero l, mul_zero]
                    -- Diagonal terms equal single-sample variance
                    have hdiag : ∀ i, ∫ ω, Y i ω * Y i ω ∂ν = ∫ o, ((vecθ θ R o).ofLp j - θ.ofLp j)^2 ∂μ := by
                      intro i; simp only [Y]
                      have hmeas : AEStronglyMeasurable (fun o : Option (Fin d) => ((vecθ θ R o).ofLp j - θ.ofLp j)^2) μ := by
                        exact Measurable.aestronglyMeasurable (measurable_of_countable _)
                      have heq := MeasureTheory.integral_comp_eval (μ := fun _ : Fin k => μ) (i := i) hmeas
                      simp only [μ, ν] at heq ⊢; convert heq using 2; ext ω; ring
                    -- Simplify sum: only diagonal terms survive
                    have hsum_eq : ∑ i : Fin k, ∑ l : Fin k, ∫ ω, Y i ω * Y l ω ∂ν = ∑ i : Fin k, ∫ o, ((vecθ θ R o).ofLp j - θ.ofLp j)^2 ∂μ := by
                      congr 1; ext i
                      rw [Finset.sum_eq_single (a := i)]
                      · exact hdiag i
                      · intro l _ hli; exact hcross i l (Ne.symm hli)
                      · intro hi; exact (hi (Finset.mem_univ i)).elim
                    rw [hsum_eq, Finset.sum_const, Finset.card_fin]
                    -- Now k⁻² * (k * ∫ ...) = k⁻¹ * ∫ ...
                    have halg : ((↑k)⁻¹ : ℝ) ^ 2 * (↑k * ∫ o, ((vecθ θ R o).ofLp j - θ.ofLp j)^2 ∂μ) =
                                (↑k)⁻¹ * ∫ o, ((vecθ θ R o).ofLp j - θ.ofLp j)^2 ∂μ := by
                      have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
                      field_simp
                    rw [nsmul_eq_mul, halg]
                _ ≤ (k : ℝ)⁻¹ * (R * ‖θ j‖) := by
                    apply mul_le_mul_of_nonneg_left hsingle_var (inv_nonneg.mpr (le_of_lt hkpos))
                _ = R * ‖θ j‖ / k := by rw [mul_comm, div_eq_mul_inv]
    -- Sum the coordinate bounds
    calc ∑ j, ∫ ω, ((avgθ θ R k ω).ofLp j - θ.ofLp j) ^ 2 ∂ν
        ≤ ∑ j, R * ‖θ j‖ / k := Finset.sum_le_sum (fun j _ => hcoord_bound j)
      _ = R / k * ∑ j, ‖θ j‖ := by rw [← Finset.sum_div, ← Finset.mul_sum]; ring
      _ = R / k * l1norm θ := by rfl
      _ ≤ R / k * R := by
          apply mul_le_mul_of_nonneg_left hθ
          by_cases hk0 : k = 0
          · simp [hk0]
          · exact div_nonneg (le_of_lt hR) (Nat.cast_nonneg k)
      _ = R ^ 2 / k := by ring
  -- apply first moment method
  have hint : Integrable (fun ω => dist (avgθ θ R k ω) θ ^ 2) ν := by
    -- finite space integrability
    have : Finite (Fin k → Option (Fin d)) := by
      infer_instance
    exact (Integrable.of_finite (μ := ν))
  obtain ⟨f, hf⟩ :=
    (MeasureTheory.exists_le_integral (μ := ν)
      (f := fun ω => dist (avgθ θ R k ω) θ ^ 2) hint)
  -- compare to eps^2
  have hk' : R ^ 2 / (k : ℝ) ≤ eps ^ 2 := by
    -- from hk
    have hk_rearranged : R ^ 2 ≤ eps ^ 2 * (k : ℝ) := by
      rw [mul_comm]; exact hk
    have hkpos : 0 < (k : ℝ) := by
      by_cases hk0 : k = 0
      · -- if k=0, then hk implies R=0, contradiction with hR
        exfalso
        have hR2 : R ^ 2 ≤ 0 := by
          have : R ^ 2 ≤ (k : ℝ) * eps ^ 2 := hk
          simp only [hk0, Nat.cast_zero, zero_mul] at this
          exact this
        have hRpos2 : 0 < R ^ 2 := sq_pos_of_pos hR
        linarith
      · exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    exact (div_le_iff₀ hkpos).2 hk_rearranged
  have hdist : dist (avgθ θ R k f) θ ^ 2 ≤ eps ^ 2 := by
    exact le_trans hf (le_trans hbound hk')
  have hdist' : dist (avgθ θ R k f) θ ≤ eps := by
    -- take square root
    have hnonneg : 0 ≤ dist (avgθ θ R k f) θ := dist_nonneg
    have hnonneg' : 0 ≤ eps := le_of_lt hε
    exact (sq_le_sq₀ hnonneg hnonneg').1 hdist
  exact ⟨f, hdist'⟩
