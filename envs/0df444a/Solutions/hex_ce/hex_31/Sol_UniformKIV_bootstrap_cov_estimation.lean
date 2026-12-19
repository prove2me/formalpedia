-- Prove2me | solution 1 for UniformKIV.bootstrap_cov_estimation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:57:51.189512+00:00
-- url     : https://prove2.me/submissions/77776f4e-cb59-4c14-b343-8ea40cd8fef3

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Theorems.hex_42.hex_f0.Thm_UniformKIV_bounded_bernstein_tail
import Theorems.hex_34.hex_b2.Thm_UniformKIV_finite_rank_tail

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

set_option linter.unusedSectionVars false

namespace UniformKIV.B6

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]

/-- Bernstein's inequality for the image of a sample under a measurable map. -/
lemma bern_push (ρ : Measure H) [IsProbabilityMeasure ρ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    (f : H → E) (hf : Measurable f) (b σ : ℝ) (hσ : 0 ≤ σ)
    (hb : ∀ᵐ x ∂ρ, ‖f x‖ ≤ b) (hmean : ∫ x, f x ∂ρ = 0) (hvar : ∫ x, ‖f x‖ ^ 2 ∂ρ ≤ σ ^ 2)
    (n : ℕ) (hn : 1 ≤ n) (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    (Measure.pi (fun _ : Fin n => ρ)
      {u | 3 * σ * Real.sqrt (Real.log (2 / η)) + 4 * b * Real.log (2 / η) / Real.sqrt n <
        ‖(Real.sqrt n)⁻¹ • ∑ i, f (u i)‖}).toReal ≤ η := by
  have : IsProbabilityMeasure (ρ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  have hb' : ∀ᵐ y ∂(ρ.map f), ‖y‖ ≤ b :=
    (ae_map_iff hf.aemeasurable (measurableSet_le measurable_norm measurable_const)).mpr hb
  have hmean' : ∫ y, y ∂(ρ.map f) = 0 := by
    rw [integral_map (f := fun y : E => y) hf.aemeasurable aestronglyMeasurable_id]; exact hmean
  have hvar' : ∫ y, ‖y‖ ^ 2 ∂(ρ.map f) ≤ σ ^ 2 := by
    rw [integral_map (f := fun y : E => ‖y‖ ^ 2) hf.aemeasurable
      (continuous_norm.pow 2).aestronglyMeasurable]; exact hvar
  have key := UniformKIV.bounded_bernstein_tail (ρ.map f) b σ hσ hb' hmean' hvar' n hn η hη0 hη1
  have hpi : (Measure.pi (fun _ : Fin n => ρ)).map (fun u i => f (u i)) =
      Measure.pi (fun _ : Fin n => ρ.map f) :=
    Measure.pi_map_pi (fun _ => hf.aemeasurable)
  have hmeas : Measurable (fun (u : Fin n → H) (i : Fin n) => f (u i)) := by fun_prop
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) ?_) key
  rw [← hpi]
  exact Measure.le_map_apply hmeas.aemeasurable _

lemma a_nonneg (ρ : Measure H) [IsProbabilityMeasure ρ] (a : ℝ) (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a) :
    0 ≤ a := by
  obtain ⟨x, hx⟩ := ha.exists
  exact (norm_nonneg _).trans hx

lemma proj_sq {k : ℕ} (v : Fin k → H) (hv : Orthonormal ℝ v) (x : H) :
    ‖x - ∑ j, ⟪v j, x⟫_ℝ • v j‖ ^ 2 = ‖x‖ ^ 2 - ∑ j, ⟪v j, x⟫_ℝ ^ 2 := by
  have h1 : ⟪x, ∑ j, ⟪v j, x⟫_ℝ • v j⟫_ℝ = ∑ j, ⟪v j, x⟫_ℝ ^ 2 := by
    simp only [inner_sum, inner_smul_right, real_inner_comm x, sq]
  have h2 : ‖∑ j, ⟪v j, x⟫_ℝ • v j‖ ^ 2 = ∑ j, ⟪v j, x⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_smul_left, hv.inner_right_fintype, sq, conj_trivial]
  rw [norm_sub_sq_real, h1, h2]; ring

lemma bessel {k : ℕ} (v : Fin k → H) (hv : Orthonormal ℝ v) (x : H) :
    ∑ j, ⟪v j, x⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
  have := proj_sq v hv x
  have h0 := sq_nonneg ‖x - ∑ j, ⟪v j, x⟫_ℝ • v j‖
  linarith

lemma int_norm_sq_le (ρ : Measure H) [IsProbabilityMeasure ρ] (a : ℝ) (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a) :
    ∫ x, ‖x‖ ^ 2 ∂ρ ≤ localWidth (∫ x, outer x x ∂ρ) 0 ^ 2 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨k, hk, v, -, h⟩ := UniformKIV.finite_rank_tail ρ a ha 0 ε hε
  obtain rfl : k = 0 := by omega
  simpa using h

lemma var_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (ρ : Measure H) [IsProbabilityMeasure ρ] (g : H → E) (hg : Integrable g ρ)
    (hg2 : Integrable (fun x => ‖g x‖ ^ 2) ρ) :
    ∫ x, ‖g x - ∫ y, g y ∂ρ‖ ^ 2 ∂ρ ≤ ∫ x, ‖g x‖ ^ 2 ∂ρ := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∫ y, g y ∂ρ := ⟨_, rfl⟩
  rw [← hS]
  have hexp : ∀ x, ‖g x - S‖ ^ 2 = (‖g x‖ ^ 2 - 2 * ⟪S, g x⟫_ℝ) + ‖S‖ ^ 2 := fun x => by
    rw [norm_sub_sq_real, real_inner_comm]
  simp_rw [hexp]
  have hi1 : Integrable (fun x => 2 * ⟪S, g x⟫_ℝ) ρ := (hg.const_inner S).const_mul 2
  rw [integral_add (f := fun x => ‖g x‖ ^ 2 - 2 * ⟪S, g x⟫_ℝ) (hg2.sub hi1) (integrable_const _), integral_sub hg2 hi1,
    integral_const_mul, integral_inner hg, ← hS, real_inner_self_eq_norm_sq, integral_const]
  simp only [probReal_univ, one_smul]
  nlinarith [sq_nonneg ‖S‖]

/-- The rank-one matrix `(⟪v i, u⟫ ⟪v j, u⟫)_{i,j}` as a vector of `ℝ^{k×k}`. -/
noncomputable def M {k : ℕ} (v : Fin k → H) (u : H) : EuclideanSpace ℝ (Fin k × Fin k) :=
  WithLp.toLp 2 (fun p => ⟪v p.1, u⟫_ℝ * ⟪v p.2, u⟫_ℝ)

lemma M_apply {k : ℕ} (v : Fin k → H) (u : H) (p : Fin k × Fin k) :
    M v u p = ⟪v p.1, u⟫_ℝ * ⟪v p.2, u⟫_ℝ := rfl

lemma M_continuous {k : ℕ} (v : Fin k → H) : Continuous (M v) := by
  unfold M
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => by fun_prop)

lemma norm_M {k : ℕ} (v : Fin k → H) (u : H) : ‖M v u‖ = ∑ i, ⟪v i, u⟫_ℝ ^ 2 := by
  rw [EuclideanSpace.norm_eq]
  have : ∑ p, ‖M v u p‖ ^ 2 = (∑ i, ⟪v i, u⟫_ℝ ^ 2) ^ 2 := by
    simp only [M_apply, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type, mul_pow]
    rw [sq (∑ i, ⟪v i, u⟫_ℝ ^ 2), Finset.sum_mul_sum]
  rw [this, Real.sqrt_sq (Finset.sum_nonneg fun i _ => sq_nonneg _)]

lemma norm_M_le {k : ℕ} (v : Fin k → H) (hv : Orthonormal ℝ v) (u : H) : ‖M v u‖ ≤ ‖u‖ ^ 2 := by
  rw [norm_M]; exact bessel v hv u

lemma part2_arith {t L S n s a : ℝ} (hs : 0 < s) (hn : n = s ^ 2) (ht : 0 ≤ t)
    (h : t + 3 * a * Real.sqrt (t * L / n) + 4 * a ^ 2 * L / n < n⁻¹ * S) :
    3 * (a * Real.sqrt t) * Real.sqrt L + 4 * a ^ 2 * L / s < |s⁻¹ * (S - n * t)| := by
  have hsq : Real.sqrt (t * L / n) = Real.sqrt t * Real.sqrt L / s := by
    rw [Real.sqrt_div' _ (by rw [hn]; positivity), Real.sqrt_mul ht, hn,
      Real.sqrt_sq hs.le]
  rw [hsq, hn] at h
  have e : s⁻¹ * (S - s ^ 2 * t) = s * ((s ^ 2)⁻¹ * S - t) := by
    field_simp
  have h2 : s * (3 * (a * Real.sqrt t) * Real.sqrt L / s ^ 2 * s + 4 * a ^ 2 * L / s ^ 2) <
      s * ((s ^ 2)⁻¹ * S - t) := by
    refine mul_lt_mul_of_pos_left ?_ hs
    have e2 : 3 * a * (Real.sqrt t * Real.sqrt L / s) =
        3 * (a * Real.sqrt t) * Real.sqrt L / s ^ 2 * s := by
      field_simp
    linarith
  have e3 : s * (3 * (a * Real.sqrt t) * Real.sqrt L / s ^ 2 * s + 4 * a ^ 2 * L / s ^ 2) =
      3 * (a * Real.sqrt t) * Real.sqrt L + 4 * a ^ 2 * L / s := by
    field_simp
  rw [hn, e]
  exact lt_of_lt_of_le (e3 ▸ h2) (le_abs_self _)

lemma part2 (ρ : Measure H) [IsProbabilityMeasure ρ] (a : ℝ) (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a)
    (n k : ℕ) (hn : 1 ≤ n) (v : Fin k → H) (hv : Orthonormal ℝ v)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    (Measure.pi (fun _ : Fin n => ρ) {u |
        (∫ x, ‖x - ∑ j, ⟪v j, x⟫_ℝ • v j‖ ^ 2 ∂ρ) +
          3 * a * Real.sqrt ((∫ x, ‖x - ∑ j, ⟪v j, x⟫_ℝ • v j‖ ^ 2 ∂ρ) * Real.log (2 / η) / n) +
          4 * a ^ 2 * Real.log (2 / η) / n <
        (n : ℝ)⁻¹ * ∑ l, ‖u l - ∑ j, ⟪v j, u l⟫_ℝ • v j‖ ^ 2}).toReal ≤ η := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : H → ℝ, ξ = fun x => ‖x - ∑ j, ⟪v j, x⟫_ℝ • v j‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = ∫ x, ξ x ∂ρ := ⟨_, rfl⟩
  have ha0 := a_nonneg ρ a ha
  have hξc : Continuous ξ := by rw [hξ]; fun_prop
  have hξ0 : ∀ x, 0 ≤ ξ x := fun x => by rw [hξ]; positivity
  have hξle : ∀ x, ξ x ≤ ‖x‖ ^ 2 := fun x => by
    rw [hξ]; dsimp only; rw [proj_sq v hv x]
    have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => sq_nonneg ⟪v j, x⟫_ℝ)
    linarith
  have hξa : ∀ᵐ x ∂ρ, ξ x ≤ a ^ 2 := ha.mono fun x hx =>
    (hξle x).trans (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have hξint : Integrable ξ ρ := Integrable.of_bound hξc.aestronglyMeasurable (a ^ 2)
    (hξa.mono fun x hx => by rw [Real.norm_eq_abs, abs_of_nonneg (hξ0 x)]; exact hx)
  have ht0 : 0 ≤ t := ht ▸ integral_nonneg hξ0
  have hta : t ≤ a ^ 2 := by
    rw [ht]
    calc ∫ x, ξ x ∂ρ ≤ ∫ _x, a ^ 2 ∂ρ := integral_mono_ae hξint (integrable_const _) hξa
      _ = a ^ 2 := by simp
  have hb : ∀ᵐ x ∂ρ, ‖ξ x - t‖ ≤ a ^ 2 := hξa.mono fun x hx => by
    rw [Real.norm_eq_abs, abs_sub_le_iff]; constructor <;> linarith [hξ0 x]
  have hmean : ∫ x, (ξ x - t) ∂ρ = 0 := by
    rw [integral_sub hξint (integrable_const _), integral_const]; simp [← ht]
  have hvar : ∫ x, ‖ξ x - t‖ ^ 2 ∂ρ ≤ (a * Real.sqrt t) ^ 2 := by
    have hpt : ∀ᵐ x ∂ρ, ‖ξ x - t‖ ^ 2 ≤ (a ^ 2 - 2 * t) * ξ x + t ^ 2 :=
      hξa.mono fun x hx => by
        rw [Real.norm_eq_abs, sq_abs]
        have h0 := hξ0 x
        have : ξ x * ξ x ≤ a ^ 2 * ξ x := mul_le_mul_of_nonneg_right hx h0
        nlinarith
    have hi : Integrable (fun x => (a ^ 2 - 2 * t) * ξ x + t ^ 2) ρ :=
      (hξint.const_mul _).add (integrable_const _)
    have hi2 : Integrable (fun x => ‖ξ x - t‖ ^ 2) ρ :=
      Integrable.of_bound ((hξc.sub continuous_const).norm.pow 2).aestronglyMeasurable ((a ^ 2) ^ 2)
        (hb.mono fun x hx => by
          rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
    calc ∫ x, ‖ξ x - t‖ ^ 2 ∂ρ ≤ ∫ x, ((a ^ 2 - 2 * t) * ξ x + t ^ 2) ∂ρ :=
          integral_mono_ae hi2 hi hpt
      _ = (a ^ 2 - 2 * t) * t + t ^ 2 := by
          rw [integral_add (hξint.const_mul _) (integrable_const _), integral_const_mul, ← ht,
            integral_const]
          simp
      _ ≤ (a * Real.sqrt t) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt ht0]; nlinarith [sq_nonneg t]
  have key := bern_push ρ (fun x => ξ x - t) (hξc.measurable.sub measurable_const) (a ^ 2)
    (a * Real.sqrt t) (mul_nonneg ha0 (Real.sqrt_nonneg _)) hb hmean hvar n hn η hη0 hη1
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)) key
  intro u hu
  simp only [Set.mem_ofPred_eq] at hu ⊢
  have hsum : ∑ l, ‖u l - ∑ j, ⟪v j, u l⟫_ℝ • v j‖ ^ 2 = ∑ l, ξ (u l) := by rw [hξ]
  have hint : ∫ x, ‖x - ∑ j, ⟪v j, x⟫_ℝ • v j‖ ^ 2 ∂ρ = t := by rw [ht, hξ]
  rw [hsum, hint] at hu
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hR : ‖(Real.sqrt n)⁻¹ • ∑ i, (ξ (u i) - t)‖ =
      |(Real.sqrt n)⁻¹ * (∑ l, ξ (u l) - n * t)| := by
    rw [Real.norm_eq_abs, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hR]
  exact part2_arith hs (Real.sq_sqrt (Nat.cast_nonneg n)).symm ht0 hu

lemma D1_eq {k n : ℕ} (hn : 1 ≤ n) (v : Fin k → H) (A : H →L[ℝ] H)
    (S : EuclideanSpace ℝ (Fin k × Fin k))
    (hS : ∀ i j, S (i, j) = ⟪v i, A (v j)⟫_ℝ) (u : Fin n → H) :
    Real.sqrt (∑ i, ∑ j, ((n : ℝ)⁻¹ * ∑ l, ⟪v i, u l⟫_ℝ * ⟪v j, u l⟫_ℝ -
          ⟪v i, (n : ℝ)⁻¹ • ∑ l, u l⟫_ℝ * ⟪v j, (n : ℝ)⁻¹ • ∑ l, u l⟫_ℝ -
          ⟪v i, A (v j)⟫_ℝ) ^ 2) =
    ‖(n : ℝ)⁻¹ • ∑ l, (M v (u l) - S) - M v ((n : ℝ)⁻¹ • ∑ l, u l)‖ := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  congr 1
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, M_apply, ← hS, WithLp.ofLp_sum,
    Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma outer_integrable (ρ : Measure H) [IsProbabilityMeasure ρ] (a : ℝ)
    (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a) : Integrable (fun x : H => outer x x) ρ := by
  have ha0 := a_nonneg ρ a ha
  have hc : Continuous (fun x : H => outer x x) := by unfold outer; fun_prop
  refine Integrable.of_bound hc.aestronglyMeasurable (a ^ 2) (ha.mono fun x hx => ?_)
  rw [outer, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, sq]
  exact mul_le_mul hx hx (norm_nonneg _) ha0

lemma S_apply (ρ : Measure H) [IsProbabilityMeasure ρ] (a : ℝ) (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a)
    {k : ℕ} (v : Fin k → H) (hMint : Integrable (M v) ρ) (i j : Fin k) :
    (∫ x, M v x ∂ρ) (i, j) = ⟪v i, (∫ x, outer x x ∂ρ) (v j)⟫_ℝ := by
  have hO := outer_integrable ρ a ha
  have h1 : (∫ x, M v x ∂ρ) (i, j) = ∫ x, M v x (i, j) ∂ρ := by
    have := (EuclideanSpace.proj (𝕜 := ℝ) (i, j)).integral_comp_comm hMint
    simpa using this.symm
  rw [h1, ContinuousLinearMap.integral_apply hO, ← integral_inner (hO.apply_continuousLinearMap _)]
  congr 1
  ext x
  simp only [M_apply, outer, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_smul_right]
  rw [real_inner_comm x (v j)]
  ring

lemma arith_w {s q L y c d : ℝ} (hs : 0 < s) (hq : L = q ^ 2) (hy : y ≤ c * q + d * L / s) :
    s⁻¹ * y ≤ c * (q / s) + d * (q / s) ^ 2 := by
  have := mul_le_mul_of_nonneg_left hy (inv_nonneg.2 hs.le)
  have e : s⁻¹ * (c * q + d * L / s) = c * (q / s) + d * (q / s) ^ 2 := by
    rw [hq]; field_simp
  linarith

lemma arith_final {a σ0 x D w1 w2 : ℝ} (hw1 : w1 ≤ 3 * (a * σ0) * x + 4 * (2 * a ^ 2) * x ^ 2)
    (hw2 : 0 ≤ w2) (hw2' : w2 ≤ 3 * a * x + 4 * a * x ^ 2) (hD : D ≤ w1 + w2 ^ 2) :
    D ≤ 3 * a * σ0 * x + 26 * a ^ 2 * x ^ 2 + 32 * a ^ 2 * (x ^ 2) ^ 2 := by
  have h1 : w2 ^ 2 ≤ (3 * a * x + 4 * a * x ^ 2) ^ 2 := pow_le_pow_left₀ hw2 hw2' 2
  have e : 18 * a ^ 2 * x ^ 2 + 32 * a ^ 2 * (x ^ 2) ^ 2 - (3 * a * x + 4 * a * x ^ 2) ^ 2 =
      (a * x * (3 - 4 * x)) ^ 2 := by ring
  have h2 := sq_nonneg (a * x * (3 - 4 * x))
  have e2 : 3 * (a * σ0) * x + 4 * (2 * a ^ 2) * x ^ 2 = 3 * a * σ0 * x + 8 * a ^ 2 * x ^ 2 := by
    ring
  linarith

lemma part1 (ρ : Measure H) [IsProbabilityMeasure ρ] (a : ℝ) (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a)
    (hmean : ∫ x, x ∂ρ = 0) (n k : ℕ) (hn : 1 ≤ n) (v : Fin k → H) (hv : Orthonormal ℝ v)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    (Measure.pi (fun _ : Fin n => ρ) {u | 3 * a * localWidth (∫ x, outer x x ∂ρ) 0 *
          Real.sqrt (Real.log (2 / η) / n) + 26 * a ^ 2 * Real.log (2 / η) / n +
          32 * a ^ 2 * Real.log (2 / η) ^ 2 / (n : ℝ) ^ 2 <
        Real.sqrt (∑ i, ∑ j, ((n : ℝ)⁻¹ * ∑ l, ⟪v i, u l⟫_ℝ * ⟪v j, u l⟫_ℝ -
          ⟪v i, (n : ℝ)⁻¹ • ∑ l, u l⟫_ℝ * ⟪v j, (n : ℝ)⁻¹ • ∑ l, u l⟫_ℝ -
          ⟪v i, (∫ x, outer x x ∂ρ) (v j)⟫_ℝ) ^ 2)}).toReal ≤ 2 * η := by
  have ha0 := a_nonneg ρ a ha
  have hσw := int_norm_sq_le ρ a ha
  obtain ⟨σ0, hσ0⟩ : ∃ σ0, σ0 = localWidth (∫ x, outer x x ∂ρ) 0 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ x, outer x x ∂ρ := ⟨_, rfl⟩
  rw [← hσ0] at hσw ⊢
  rw [← hA]
  have hσ00 : 0 ≤ σ0 := hσ0 ▸ Real.sqrt_nonneg _
  have hMa : ∀ᵐ x ∂ρ, ‖M v x‖ ≤ a ^ 2 := ha.mono fun x hx =>
    (norm_M_le v hv x).trans (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have hMint : Integrable (M v) ρ :=
    Integrable.of_bound (M_continuous v).aestronglyMeasurable _ hMa
  have hM2int : Integrable (fun x => ‖M v x‖ ^ 2) ρ :=
    Integrable.of_bound ((M_continuous v).norm.pow 2).aestronglyMeasurable ((a ^ 2) ^ 2)
      (hMa.mono fun x hx => by
        rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have hSapp : ∀ i j, (∫ x, M v x ∂ρ) (i, j) = ⟪v i, A (v j)⟫_ℝ := fun i j => by
    rw [hA]; exact S_apply ρ a ha v hMint i j
  obtain ⟨S, hS⟩ : ∃ S, S = ∫ x, M v x ∂ρ := ⟨_, rfl⟩
  rw [← hS] at hSapp
  have hSa : ‖S‖ ≤ a ^ 2 := by
    rw [hS]; simpa using norm_integral_le_of_norm_le_const hMa
  -- Bernstein in `ℝ^{k×k}`
  have hb1 : ∀ᵐ x ∂ρ, ‖M v x - S‖ ≤ 2 * a ^ 2 := hMa.mono fun x hx =>
    (norm_sub_le _ _).trans (by linarith)
  have hmean1 : ∫ x, (M v x - S) ∂ρ = 0 := by
    rw [integral_sub hMint (integrable_const _), integral_const, ← hS]; simp
  have hvar1 : ∫ x, ‖M v x - S‖ ^ 2 ∂ρ ≤ (a * σ0) ^ 2 := by
    rw [hS]
    refine (var_le ρ (M v) hMint hM2int).trans ?_
    have hx2int : Integrable (fun x : H => a ^ 2 * ‖x‖ ^ 2) ρ :=
      (Integrable.of_bound (by fun_prop : Continuous fun x : H => ‖x‖ ^ 2).aestronglyMeasurable
        (a ^ 2)
        (ha.mono fun x hx => by
          rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) hx 2)).const_mul _
    calc ∫ x, ‖M v x‖ ^ 2 ∂ρ ≤ ∫ x, a ^ 2 * ‖x‖ ^ 2 ∂ρ :=
          integral_mono_ae hM2int hx2int (ha.mono fun x hx => by
            have h1 := norm_M_le v hv x
            have hx2 : ‖x‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
            calc ‖M v x‖ ^ 2 ≤ (‖x‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
              _ = ‖x‖ ^ 2 * ‖x‖ ^ 2 := by ring
              _ ≤ a ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hx2 (sq_nonneg _))
      _ = a ^ 2 * ∫ x, ‖x‖ ^ 2 ∂ρ := integral_const_mul _ _
      _ ≤ a ^ 2 * σ0 ^ 2 := mul_le_mul_of_nonneg_left hσw (sq_nonneg a)
      _ = (a * σ0) ^ 2 := by ring
  have key1 := bern_push ρ (fun x => M v x - S) ((M_continuous v).measurable.sub measurable_const)
    (2 * a ^ 2) (a * σ0) (mul_nonneg ha0 hσ00) hb1 hmean1 hvar1 n hn η hη0 hη1
  -- Bernstein in `H`
  have hvar2 : ∫ x, ‖x‖ ^ 2 ∂ρ ≤ a ^ 2 := by
    calc ∫ x, ‖x‖ ^ 2 ∂ρ ≤ ∫ _x, a ^ 2 ∂ρ :=
          integral_mono_ae
            (Integrable.of_bound (by fun_prop : Continuous fun x : H => ‖x‖ ^ 2).aestronglyMeasurable
        (a ^ 2)
              (ha.mono fun x hx => by
                rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) hx 2))
            (integrable_const _)
            (ha.mono fun x hx => pow_le_pow_left₀ (norm_nonneg _) hx 2)
      _ = a ^ 2 := by simp
  have key2 := UniformKIV.bounded_bernstein_tail ρ a a ha0 ha hmean hvar2 n hn η hη0 hη1
  -- inclusion
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsn : (n : ℝ) = Real.sqrt n ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
  have hL : 0 ≤ Real.log (2 / η) :=
    Real.log_nonneg (by rw [le_div_iff₀ hη0]; linarith)
  have hq : Real.log (2 / η) = Real.sqrt (Real.log (2 / η)) ^ 2 := (Real.sq_sqrt hL).symm
  have hx : Real.sqrt (Real.log (2 / η) / n) = Real.sqrt (Real.log (2 / η)) / Real.sqrt n :=
    Real.sqrt_div' _ (Nat.cast_nonneg n)
  have hninv : ((n : ℝ))⁻¹ = (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ := by
    rw [← mul_inv, ← sq, ← hsn]
  have hsub : {u : Fin n → H | 3 * a * σ0 *
          Real.sqrt (Real.log (2 / η) / n) + 26 * a ^ 2 * Real.log (2 / η) / n +
          32 * a ^ 2 * Real.log (2 / η) ^ 2 / (n : ℝ) ^ 2 <
        Real.sqrt (∑ i, ∑ j, ((n : ℝ)⁻¹ * ∑ l, ⟪v i, u l⟫_ℝ * ⟪v j, u l⟫_ℝ -
          ⟪v i, (n : ℝ)⁻¹ • ∑ l, u l⟫_ℝ * ⟪v j, (n : ℝ)⁻¹ • ∑ l, u l⟫_ℝ -
          ⟪v i, A (v j)⟫_ℝ) ^ 2)} ⊆
      {u | 3 * (a * σ0) * Real.sqrt (Real.log (2 / η)) +
          4 * (2 * a ^ 2) * Real.log (2 / η) / Real.sqrt n <
          ‖(Real.sqrt n)⁻¹ • ∑ i, (M v (u i) - S)‖} ∪
      {u | 3 * a * Real.sqrt (Real.log (2 / η)) + 4 * a * Real.log (2 / η) / Real.sqrt n <
          ‖(Real.sqrt n)⁻¹ • ∑ i, u i‖} := by
    intro u hu
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc hu
    obtain ⟨hc1, hc2⟩ := hc
    rw [D1_eq hn v A S hSapp u] at hu
    have hw1 := arith_w hs hq hc1
    have hw2 := arith_w hs hq hc2
    have hD : ‖(n : ℝ)⁻¹ • ∑ l, (M v (u l) - S) - M v ((n : ℝ)⁻¹ • ∑ l, u l)‖ ≤
        (Real.sqrt n)⁻¹ * ‖(Real.sqrt n)⁻¹ • ∑ i, (M v (u i) - S)‖ +
          ((Real.sqrt n)⁻¹ * ‖(Real.sqrt n)⁻¹ • ∑ i, u i‖) ^ 2 := by
      refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
      · rw [hninv, mul_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]
      · refine (norm_M_le v hv _).trans (le_of_eq ?_)
        rw [hninv, mul_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]
    have hfin := arith_final hw1 (mul_nonneg (inv_nonneg.2 hs.le) (norm_nonneg _)) hw2 hD
    have hx3 : Real.sqrt (Real.log (2 / η) / n) ^ 2 = Real.log (2 / η) / n :=
      Real.sq_sqrt (div_nonneg hL (Nat.cast_nonneg n))
    rw [← hx, hx3] at hfin
    have e : 3 * a * σ0 * Real.sqrt (Real.log (2 / η) / n) + 26 * a ^ 2 * Real.log (2 / η) / n +
        32 * a ^ 2 * Real.log (2 / η) ^ 2 / (n : ℝ) ^ 2 =
        3 * a * σ0 * Real.sqrt (Real.log (2 / η) / n) + 26 * a ^ 2 * (Real.log (2 / η) / n) +
        32 * a ^ 2 * (Real.log (2 / η) / n) ^ 2 := by ring
    rw [e] at hu
    linarith
  calc _ ≤ (Measure.pi (fun _ : Fin n => ρ) _).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ η + η := add_le_add key1 key2
    _ = 2 * η := by ring

end UniformKIV.B6

open UniformKIV.B6 in
theorem solution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (ρ : Measure H) [IsProbabilityMeasure ρ] (a : ℝ) (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a)
    (hmean : ∫ x, x ∂ρ = 0) (n k : ℕ) (hn : 1 ≤ n) (v : Fin k → H) (hv : Orthonormal ℝ v)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    (Measure.pi (fun _ : Fin n => ρ) {u | 3 * a * localWidth (∫ x, outer x x ∂ρ) 0 *
          Real.sqrt (Real.log (2 / η) / n) + 26 * a ^ 2 * Real.log (2 / η) / n +
          32 * a ^ 2 * Real.log (2 / η) ^ 2 / (n : ℝ) ^ 2 <
        Real.sqrt (∑ i, ∑ j, ((n : ℝ)⁻¹ * ∑ l, ⟪v i, u l⟫_ℝ * ⟪v j, u l⟫_ℝ -
          ⟪v i, (n : ℝ)⁻¹ • ∑ l, u l⟫_ℝ * ⟪v j, (n : ℝ)⁻¹ • ∑ l, u l⟫_ℝ -
          ⟪v i, (∫ x, outer x x ∂ρ) (v j)⟫_ℝ) ^ 2)}).toReal ≤ 2 * η ∧
    (Measure.pi (fun _ : Fin n => ρ) {u |
        (∫ x, ‖x - ∑ j, ⟪v j, x⟫_ℝ • v j‖ ^ 2 ∂ρ) +
          3 * a * Real.sqrt ((∫ x, ‖x - ∑ j, ⟪v j, x⟫_ℝ • v j‖ ^ 2 ∂ρ) * Real.log (2 / η) / n) +
          4 * a ^ 2 * Real.log (2 / η) / n <
        (n : ℝ)⁻¹ * ∑ l, ‖u l - ∑ j, ⟪v j, u l⟫_ℝ • v j‖ ^ 2}).toReal ≤ η :=
  ⟨part1 ρ a ha hmean n k hn v hv η hη0 hη1, part2 ρ a ha n k hn v hv η hη0 hη1⟩
