-- Prove2me | solution 1 for CondGeoVerif.bessel_count
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-03T23:34:42.922099+00:00
-- url     : https://prove2.me/submissions/000cc84e-01e3-4de9-8151-df8777343e37

import Mathlib

set_option autoImplicit false

open MeasureTheory

namespace CondGeoVerifAux

theorem bessel {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {N : ℕ}
    (F : Fin N → Ω → ℝ) (hF : ∀ j, MemLp (F j) 2 ν)
    (horth : ∀ i j, i ≠ j → ∫ ω, F i ω * F j ω ∂ν = 0)
    (hn : ∀ j, 0 < ∫ ω, F j ω ^ 2 ∂ν)
    (e : Ω → ℝ) (he2 : MemLp e 2 ν) :
    ∑ j, |∫ ω, e ω * F j ω ∂ν| ^ 2 / ∫ ω, F j ω ^ 2 ∂ν ≤ ∫ ω, e ω ^ 2 ∂ν := by
  have hieF : ∀ j, Integrable (fun ω => e ω * F j ω) ν := fun j => he2.integrable_mul (hF j)
  have hiFF : ∀ i j, Integrable (fun ω => F i ω * F j ω) ν := fun i j =>
    (hF i).integrable_mul (hF j)
  have hie2 : Integrable (fun ω => e ω ^ 2) ν := he2.integrable_sq
  let a : Fin N → ℝ := fun j => ∫ ω, e ω * F j ω ∂ν
  let n : Fin N → ℝ := fun j => ∫ ω, F j ω ^ 2 ∂ν
  let c : Fin N → ℝ := fun j => a j / n j
  have hnn : ∀ j, n j ≠ 0 := fun j => (hn j).ne'
  let S1 : Ω → ℝ := fun ω => ∑ j, c j * (e ω * F j ω)
  let S2 : Ω → ℝ := fun ω => ∑ i, ∑ j, c i * c j * (F i ω * F j ω)
  have hS : ∀ ω, (e ω - ∑ j, c j * F j ω) ^ 2 = e ω ^ 2 - 2 * S1 ω + S2 ω := by
    intro ω
    have h2 : (∑ j, c j * F j ω) ^ 2 = S2 ω := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h1 : S1 ω = e ω * ∑ j, c j * F j ω := by
      simp only [S1]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, ← h2]
    ring
  have I1 : Integrable S1 ν := integrable_finsetSum _ fun j _ => (hieF j).const_mul _
  have I2 : Integrable S2 ν := integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (hiFF i j).const_mul _
  have E1 : ∫ ω, S1 ω ∂ν = ∑ j, c j * a j := by
    simp only [S1]
    rw [integral_finsetSum _ fun j _ => (hieF j).const_mul _]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have E2 : ∫ ω, S2 ω ∂ν = ∑ j, c j * c j * n j := by
    simp only [S2]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hiFF i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hiFF i j).const_mul _]
    rw [Finset.sum_eq_single i]
    · rw [integral_const_mul]
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
    · intro j _ hji
      rw [integral_const_mul, horth i j (Ne.symm hji), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hI : Integrable (fun ω => e ω ^ 2 - 2 * S1 ω) ν := hie2.sub (I1.const_mul 2)
  have hsplit : ∫ ω, (e ω - ∑ j, c j * F j ω) ^ 2 ∂ν =
      (∫ ω, e ω ^ 2 ∂ν) - 2 * (∑ j, c j * a j) + ∑ j, c j * c j * n j := by
    have h0 : ∫ ω, (e ω - ∑ j, c j * F j ω) ^ 2 ∂ν = ∫ ω, ((e ω ^ 2 - 2 * S1 ω) + S2 ω) ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall hS)
    have h1 : ∫ ω, ((e ω ^ 2 - 2 * S1 ω) + S2 ω) ∂ν =
        (∫ ω, (e ω ^ 2 - 2 * S1 ω) ∂ν) + ∫ ω, S2 ω ∂ν := integral_add hI I2
    have h2 : ∫ ω, (e ω ^ 2 - 2 * S1 ω) ∂ν = (∫ ω, e ω ^ 2 ∂ν) - ∫ ω, 2 * S1 ω ∂ν :=
      integral_sub hie2 (I1.const_mul 2)
    have h3 : ∫ ω, 2 * S1 ω ∂ν = 2 * ∫ ω, S1 ω ∂ν := integral_const_mul _ _
    rw [h0, h1, h2, h3, E1, E2]
  have hpos : 0 ≤ ∫ ω, (e ω - ∑ j, c j * F j ω) ^ 2 ∂ν := integral_nonneg fun ω => sq_nonneg _
  have hterm : ∀ j, |a j| ^ 2 / n j = 2 * (c j * a j) - c j * c j * n j := by
    intro j
    have := hnn j
    simp only [c]
    rw [sq_abs]
    field_simp
    ring
  have hsum : ∑ j, |a j| ^ 2 / n j = 2 * (∑ j, c j * a j) - ∑ j, c j * c j * n j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => hterm j
  have : ∑ j, |a j| ^ 2 / n j ≤ ∫ ω, e ω ^ 2 ∂ν := by
    rw [hsum]
    rw [hsplit] at hpos
    linarith
  exact this

end CondGeoVerifAux

theorem solution {Ω : Type} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω) {k N : ℕ}
    (hk : 1 ≤ k) {B t : ℝ} (hB : 0 < B) (ht : 0 < t) (F : Fin N → Ω → ℝ)
    (hF : ∀ j, MemLp (F j) 2 (μ : Measure Ω))
    (horth : ∀ i j, i ≠ j → ∫ ω, F i ω * F j ω ∂(μ : Measure Ω) = 0)
    (hFB : ∀ j, ∫ ω, F j ω ^ 2 ∂(μ : Measure Ω) ≤ B ^ 2)
    (e : Ω → ℝ) (he : Measurable e) (he01 : ∀ ω, 0 ≤ e ω ∧ e ω ≤ 1)
    (hwit : ∀ j, t / (16 * Real.sqrt k) < |∫ ω, e ω * F j ω ∂(μ : Measure Ω)|) :
    (N : ℝ) * (t ^ 2 / (256 * k * B ^ 2)) ≤
        ∑ j, |∫ ω, e ω * F j ω ∂(μ : Measure Ω)| ^ 2 / ∫ ω, F j ω ^ 2 ∂(μ : Measure Ω) ∧
    (0 < N → (N : ℝ) * (t ^ 2 / (256 * k * B ^ 2)) <
        ∑ j, |∫ ω, e ω * F j ω ∂(μ : Measure Ω)| ^ 2 / ∫ ω, F j ω ^ 2 ∂(μ : Measure Ω)) ∧
    ∑ j, |∫ ω, e ω * F j ω ∂(μ : Measure Ω)| ^ 2 / ∫ ω, F j ω ^ 2 ∂(μ : Measure Ω) ≤
        ∫ ω, e ω ^ 2 ∂(μ : Measure Ω) ∧
    ∫ ω, e ω ^ 2 ∂(μ : Measure Ω) ≤ 1 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hthr : 0 < t / (16 * Real.sqrt k) := div_pos ht (mul_pos (by norm_num) (Real.sqrt_pos.mpr hk'))
  have he2 : MemLp e 2 (μ : Measure Ω) :=
    MemLp.of_bound he.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [he01 ω])
  have hiF2 : ∀ j, Integrable (fun ω => F j ω ^ 2) (μ : Measure Ω) := fun j => (hF j).integrable_sq
  have hie2 : Integrable (fun ω => e ω ^ 2) (μ : Measure Ω) := he2.integrable_sq
  have hn : ∀ j, 0 < ∫ ω, F j ω ^ 2 ∂(μ : Measure Ω) := by
    intro j
    have h00 : 0 ≤ ∫ ω, F j ω ^ 2 ∂(μ : Measure Ω) := integral_nonneg fun ω => sq_nonneg _
    rcases h00.lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : (fun ω => F j ω ^ 2) =ᵐ[(μ : Measure Ω)] 0 :=
        (integral_eq_zero_iff_of_nonneg (f := fun ω => F j ω ^ 2) (fun ω => sq_nonneg (F j ω)) (hiF2 j)).mp h.symm
      have h1 : (fun ω => e ω * F j ω) =ᵐ[(μ : Measure Ω)] 0 := by
        filter_upwards [h0] with ω hω
        have : F j ω = 0 := by simpa using hω
        simp [this]
      have h2 : ∫ ω, e ω * F j ω ∂(μ : Measure Ω) = 0 := by
        rw [integral_congr_ae h1]; simp
      have h3 := hwit j
      rw [h2, abs_zero] at h3
      linarith
  have hterm : ∀ j, t ^ 2 / (256 * k * B ^ 2) <
      |∫ ω, e ω * F j ω ∂(μ : Measure Ω)| ^ 2 / ∫ ω, F j ω ^ 2 ∂(μ : Measure Ω) := by
    intro j
    have hsq : (t / (16 * Real.sqrt k)) ^ 2 < |∫ ω, e ω * F j ω ∂(μ : Measure Ω)| ^ 2 :=
      pow_lt_pow_left₀ (hwit j) hthr.le two_ne_zero
    have hsq' : (t / (16 * Real.sqrt k)) ^ 2 = t ^ 2 / (256 * k) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hk'.le]; norm_num
    rw [hsq'] at hsq
    have hB2 : 0 < B ^ 2 := by positivity
    calc t ^ 2 / (256 * k * B ^ 2) = t ^ 2 / (256 * k) / B ^ 2 := by rw [div_div]
      _ < |∫ ω, e ω * F j ω ∂(μ : Measure Ω)| ^ 2 / B ^ 2 := div_lt_div_of_pos_right hsq hB2
      _ ≤ |∫ ω, e ω * F j ω ∂(μ : Measure Ω)| ^ 2 / ∫ ω, F j ω ^ 2 ∂(μ : Measure Ω) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (hn j) (hFB j)
  have hconst : (N : ℝ) * (t ^ 2 / (256 * k * B ^ 2)) =
      ∑ _j : Fin N, t ^ 2 / (256 * k * B ^ 2) := by simp
  refine ⟨?_, ?_, CondGeoVerifAux.bessel _ F hF horth hn e he2, ?_⟩
  · rw [hconst]
    exact Finset.sum_le_sum fun j _ => (hterm j).le
  · intro hN
    rw [hconst]
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hterm j
  · calc ∫ ω, e ω ^ 2 ∂(μ : Measure Ω) ≤ ∫ _ω, (1 : ℝ) ∂(μ : Measure Ω) :=
          integral_mono hie2 (integrable_const _) fun ω => by
            have := he01 ω
            show e ω ^ 2 ≤ 1
            nlinarith
      _ = 1 := by simp
