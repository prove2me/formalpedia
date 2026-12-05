-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_esscher_mgf
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T09:39:28.304141+00:00
-- url     : https://prove2.me/submissions/ac29f0c1-ef6c-4160-9c8e-d44b848928ee

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ {Ω : Type} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Y : Ω → ℝ)
      (hY0 : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
      (hYsm : AEStronglyMeasurable Y μ),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ => ∫ ω, Real.exp (z * Y ω) ∂μ) (Set.Iio 0) ∧
      (∀ i : ℕ, ∀ z : ℝ, z < 0 →
        iteratedDeriv i (fun z : ℝ => ∫ ω, Real.exp (z * Y ω) ∂μ) z =
          ∫ ω, (Y ω) ^ i * Real.exp (z * Y ω) ∂μ) ∧
      (∀ z : ℝ, z < 0 → 0 < ∫ ω, Real.exp (z * Y ω) ∂μ) ∧
      (∫ ω, Real.exp ((0 : ℝ) * Y ω) ∂μ) = 1 := by
  intro Ω _ μ _ Y hY0 hYsm
  -- Scalar bound: t^i * exp(-(c*t)) ≤ i! / c^i for c > 0, t ≥ 0,
  -- from (c*t)^i / i! ≤ exp (c*t).
  have hbound : ∀ (i : ℕ) (c t : ℝ), 0 < c → 0 ≤ t →
      t ^ i * Real.exp (-(c * t)) ≤ (Nat.factorial i : ℝ) / c ^ i := by
    intro i c t hc ht
    have hfact : (0 : ℝ) < (Nat.factorial i : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos i)
    have hcpow : (0 : ℝ) < c ^ i := pow_pos hc i
    have h1 : (c * t) ^ i / (Nat.factorial i : ℝ) ≤ Real.exp (c * t) :=
      Real.pow_div_factorial_le_exp (c * t) (mul_nonneg hc.le ht) i
    rw [div_le_iff₀ hfact] at h1
    rw [mul_pow] at h1
    have h2 : c ^ i * t ^ i ≤ (Nat.factorial i : ℝ) * Real.exp (c * t) := by linarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
      div_mul_eq_mul_div, le_div_iff₀ hcpow]
    calc t ^ i * c ^ i = c ^ i * t ^ i := by ring
      _ ≤ (Nat.factorial i : ℝ) * Real.exp (c * t) := h2
  -- Measurability of the integrands.
  have hpow : ∀ i : ℕ, AEStronglyMeasurable (fun ω => (Y ω) ^ i) μ := by
    intro i
    induction i with
    | zero => simpa using (aestronglyMeasurable_const (μ := μ) (b := (1 : ℝ)))
    | succ i ih =>
      have he : (fun ω => (Y ω) ^ (i + 1)) = (fun ω => (Y ω) ^ i * Y ω) := by
        funext ω
        rw [pow_succ]
      rw [he]
      exact ih.mul hYsm
  have hexp : ∀ z : ℝ, AEStronglyMeasurable (fun ω => Real.exp (z * Y ω)) μ := by
    intro z
    have h := Real.continuous_exp.comp_aestronglyMeasurable (hYsm.const_mul z)
    exact h.congr (Filter.Eventually.of_forall fun ω => rfl)
  have hmeas : ∀ (i : ℕ) (z : ℝ),
      AEStronglyMeasurable (fun ω => (Y ω) ^ i * Real.exp (z * Y ω)) μ :=
    fun i z => (hpow i).mul (hexp z)
  -- Integrability of the integrands at z < 0, by the constant bound.
  have hint : ∀ (i : ℕ) (z : ℝ), z < 0 →
      Integrable (fun ω => (Y ω) ^ i * Real.exp (z * Y ω)) μ := by
    intro i z hz
    apply MeasureTheory.Integrable.of_bound (C := (Nat.factorial i : ℝ) / (-z) ^ i) (hmeas i z)
    filter_upwards [hY0] with ω hω
    have e1 : z * Y ω = -((-z) * Y ω) := by ring
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (pow_nonneg hω i) (Real.exp_pos _).le), e1]
    exact hbound i (-z) (Y ω) (by linarith) hω
  -- Differentiation under the integral at z₀ < 0, dominator constant on Iio (z₀/2).
  have hderiv : ∀ (i : ℕ) (z₀ : ℝ), z₀ < 0 →
      HasDerivAt (fun z => ∫ ω, (Y ω) ^ i * Real.exp (z * Y ω) ∂μ)
        (∫ ω, (Y ω) ^ (i + 1) * Real.exp (z₀ * Y ω) ∂μ) z₀ := by
    intro i z₀ hz₀
    have hc : (0 : ℝ) < -(z₀ / 2) := by linarith
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ)
      (F := fun z ω => (Y ω) ^ i * Real.exp (z * Y ω))
      (F' := fun z ω => (Y ω) ^ (i + 1) * Real.exp (z * Y ω))
      (s := Set.Iio (z₀ / 2)) (bound := fun _ => (Nat.factorial (i + 1) : ℝ) / (-(z₀ / 2)) ^ (i + 1))
      (Iio_mem_nhds (by linarith : z₀ < z₀ / 2))
      (Filter.Eventually.of_forall fun z => hmeas i z)
      (hint i z₀ hz₀)
      (hmeas (i + 1) z₀)
      (by
        filter_upwards [hY0] with ω hω x hx
        have hx' : x < z₀ / 2 := hx
        have hnn : 0 ≤ (Y ω) ^ (i + 1) * Real.exp (x * Y ω) :=
          mul_nonneg (pow_nonneg hω _) (Real.exp_pos _).le
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hle : (Y ω) ^ (i + 1) * Real.exp (x * Y ω)
            ≤ (Y ω) ^ (i + 1) * Real.exp ((z₀ / 2) * Y ω) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx'.le hω)) (pow_nonneg hω _)
        refine le_trans hle ?_
        have e1 : (z₀ / 2) * Y ω = -((-(z₀ / 2)) * Y ω) := by ring
        rw [e1]
        exact hbound (i + 1) (-(z₀ / 2)) (Y ω) hc hω)
      (integrable_const _)
      (by
        filter_upwards [hY0] with ω _hω x _hx
        have hd : HasDerivAt (fun z => Real.exp (z * Y ω))
            (Real.exp (x * Y ω) * Y ω) x := by
          have h1 : HasDerivAt (fun z : ℝ => z * Y ω) (Y ω) x := by
            simpa using (hasDerivAt_id x).mul_const (Y ω)
          exact h1.exp
        have h2 := hd.const_mul ((Y ω) ^ i)
        have h3 : (Y ω) ^ i * (Real.exp (x * Y ω) * Y ω)
            = (Y ω) ^ (i + 1) * Real.exp (x * Y ω) := by
          rw [pow_succ]
          ring
        rwa [h3] at h2)).2
  -- Clause (2): iterated derivatives, by induction.
  have hiter : ∀ i : ℕ, ∀ z : ℝ, z < 0 →
      iteratedDeriv i (fun z : ℝ => ∫ ω, Real.exp (z * Y ω) ∂μ) z =
        ∫ ω, (Y ω) ^ i * Real.exp (z * Y ω) ∂μ := by
    intro i
    induction i with
    | zero =>
      intro z _hz
      simp [iteratedDeriv_zero]
    | succ i ih =>
      intro z hz
      rw [iteratedDeriv_succ]
      have heq : (iteratedDeriv i (fun z : ℝ => ∫ ω, Real.exp (z * Y ω) ∂μ))
          =ᶠ[nhds z] (fun z => ∫ ω, (Y ω) ^ i * Real.exp (z * Y ω) ∂μ) := by
        filter_upwards [Iio_mem_nhds hz] with z' hz'
        exact ih z' hz'
      rw [heq.deriv_eq]
      exact (hderiv i z hz).deriv
  -- Smoothness of every derivative-form function on Iio 0, by induction on the order.
  have hcd : ∀ (n : ℕ) (i : ℕ), ContDiffOn ℝ n
      (fun z => ∫ ω, (Y ω) ^ i * Real.exp (z * Y ω) ∂μ) (Set.Iio 0) := by
    intro n
    induction n with
    | zero =>
      intro i
      rw [Nat.cast_zero, contDiffOn_zero]
      intro z hz
      exact (hderiv i z hz).continuousAt.continuousWithinAt
    | succ n ih =>
      intro i
      have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; ring
      rw [hcast, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
      refine ⟨fun z hz => (hderiv i z hz).differentiableAt.differentiableWithinAt,
        fun h => by simp at h, ?_⟩
      apply ContDiffOn.congr (ih (i + 1))
      intro z hz
      exact (hderiv i z hz).deriv
  refine ⟨?_, hiter, ?_, ?_⟩
  · have h0 : (fun z : ℝ => ∫ ω, Real.exp (z * Y ω) ∂μ)
        = (fun z => ∫ ω, (Y ω) ^ 0 * Real.exp (z * Y ω) ∂μ) := by
      funext z
      simp
    rw [h0]
    exact contDiffOn_infty.mpr (fun n => hcd n 0)
  · intro z hz
    have hi0 : Integrable (fun ω => Real.exp (z * Y ω)) μ := by
      have h := hint 0 z hz
      simpa using h
    exact integral_exp_pos hi0
  · simp
