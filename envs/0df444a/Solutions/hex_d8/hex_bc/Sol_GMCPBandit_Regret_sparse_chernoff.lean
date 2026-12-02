-- Prove2me | solution 1 for GMCPBandit.Regret.sparse_chernoff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:08:59.513157+00:00
-- url     : https://prove2.me/submissions/2d94f8cb-1439-4e3f-932d-818966f67fbb

import Mathlib

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

lemma sparse_mgf_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : Measurable Y) (B θ : ℝ) (hbd : ∀ ω, |Y ω| ≤ B) (hθ : |θ| * B ≤ 1)
    (hmean : ∫ ω, Y ω ∂P = 0) (p : ℝ) (hp : P.real {ω | Y ω ≠ 0} ≤ p) :
    mgf Y P θ ≤ Real.exp (θ ^ 2 * B ^ 2 * p) := by
  set φ : Ω → ℝ := fun ω => Real.exp (θ * Y ω) - 1 - θ * Y ω with hφ
  have hint : Integrable Y P :=
    Integrable.of_bound hY.aestronglyMeasurable B (Filter.Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using hbd ω)
  have hexpint : Integrable (fun ω => Real.exp (θ * Y ω)) P :=
    Integrable.of_bound (by fun_prop) (Real.exp (|θ| * B)) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      calc θ * Y ω ≤ |θ * Y ω| := le_abs_self _
        _ = |θ| * |Y ω| := abs_mul _ _
        _ ≤ |θ| * B := mul_le_mul_of_nonneg_left (hbd ω) (abs_nonneg _))
  set E : Set Ω := {ω | Y ω ≠ 0} with hE
  have hEm : MeasurableSet E := (hY (measurableSet_singleton 0)).compl
  have hφle : ∀ ω, φ ω ≤ E.indicator (fun _ => θ ^ 2 * B ^ 2) ω := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      have hx : |θ * Y ω| ≤ 1 := by
        rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_left (hbd ω) (abs_nonneg _)) hθ
      have h1 := Real.abs_exp_sub_one_sub_id_le hx
      have h2 : (θ * Y ω) ^ 2 ≤ θ ^ 2 * B ^ 2 := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact sq_le_sq' (by linarith [abs_le.mp (hbd ω)]) (abs_le.mp (hbd ω)).2
      exact le_trans (le_abs_self _) (h1.trans h2)
    · rw [Set.indicator_of_notMem hω]
      have : Y ω = 0 := by simpa [hE] using hω
      simp [hφ, this]
  have hφint : Integrable φ P := (hexpint.sub (integrable_const 1)).sub (hint.const_mul θ)
  have hmgf : mgf Y P θ = 1 + ∫ ω, φ ω ∂P := by
    unfold mgf
    have : (fun ω => Real.exp (θ * Y ω)) = fun ω => 1 + θ * Y ω + φ ω := by
      funext ω; simp [hφ]
    rw [this, integral_add (f := fun ω => 1 + θ * Y ω) ((integrable_const 1).add (hint.const_mul θ))
      hφint, integral_add (f := fun _ => (1 : ℝ)) (g := fun ω => θ * Y ω) (integrable_const 1)
      (hint.const_mul θ), integral_const_mul, hmean]
    simp
  have hφbd : ∫ ω, φ ω ∂P ≤ θ ^ 2 * B ^ 2 * p := by
    calc ∫ ω, φ ω ∂P ≤ ∫ ω, E.indicator (fun _ => θ ^ 2 * B ^ 2) ω ∂P :=
          integral_mono hφint ((integrable_const _).indicator hEm) hφle
      _ = θ ^ 2 * B ^ 2 * P.real E := by
          rw [integral_indicator_const _ hEm, smul_eq_mul, mul_comm]
      _ ≤ θ ^ 2 * B ^ 2 * p := mul_le_mul_of_nonneg_left hp (by positivity)
  rw [hmgf]
  linarith [Real.add_one_le_exp (θ ^ 2 * B ^ 2 * p)]

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ι : Type*} (Y : ι → Ω → ℝ) (hind : iIndepFun Y P) (hmeas : ∀ i, Measurable (Y i))
    (B : ℝ) (hB : 0 < B) (hbd : ∀ i ω, |Y i ω| ≤ B) (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0)
    (p : ι → ℝ) (hp : ∀ i, P.real {ω | Y i ω ≠ 0} ≤ p i) (S : Finset ι) (m : ℝ)
    (hm : ∑ i ∈ S, p i ≤ m) (t : ℝ) (ht : 0 < t) (htm : t ≤ 2 * m * B) :
    P.real {ω | t ≤ ∑ i ∈ S, Y i ω} ≤ Real.exp (-(t ^ 2 / (4 * m * B ^ 2))) := by
  have hm0 : 0 < m := by
    by_contra h; push Not at h; nlinarith
  set θ := t / (2 * m * B ^ 2) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθB : |θ| * B ≤ 1 := by
    rw [abs_of_nonneg hθ0, hθ, div_mul_eq_mul_div, div_le_one (by positivity)]
    calc t * B ≤ 2 * m * B * B := mul_le_mul_of_nonneg_right htm hB.le
      _ = 2 * m * B ^ 2 := by ring
  have hint : Integrable (fun ω => Real.exp (θ * (∑ i ∈ S, Y i) ω)) P := by
    refine Integrable.of_bound (by
        have : Measurable (fun ω => (∑ i ∈ S, Y i) ω) := by
          simp only [Finset.sum_apply]; exact Finset.measurable_sum S (fun i _ => hmeas i)
        fun_prop) (Real.exp (θ * (S.card * B))) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hθ0)
    rw [Finset.sum_apply]
    calc ∑ i ∈ S, Y i ω ≤ ∑ i ∈ S, B := Finset.sum_le_sum (fun i _ => (abs_le.mp (hbd i ω)).2)
      _ = S.card * B := by simp
  have h := measure_ge_le_exp_mul_mgf (X := ∑ i ∈ S, Y i) (μ := P) t hθ0 hint
  simp only [Finset.sum_apply] at h
  have hprod : mgf (∑ i ∈ S, Y i) P θ ≤ Real.exp (θ ^ 2 * B ^ 2 * m) := by
    rw [hind.mgf_sum hmeas S]
    calc ∏ i ∈ S, mgf (Y i) P θ ≤ ∏ i ∈ S, Real.exp (θ ^ 2 * B ^ 2 * p i) :=
          Finset.prod_le_prod (fun i _ => mgf_nonneg)
            (fun i _ => sparse_mgf_le P (Y i) (hmeas i) B θ (hbd i) hθB (hmean i) (p i) (hp i))
      _ = Real.exp (θ ^ 2 * B ^ 2 * ∑ i ∈ S, p i) := by
          rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ Real.exp (θ ^ 2 * B ^ 2 * m) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm (by positivity))
  have hfin : P.real {ω | t ≤ ∑ i ∈ S, Y i ω} ≤ Real.exp (-θ * t) * Real.exp (θ ^ 2 * B ^ 2 * m) :=
    le_trans h (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le)
  rw [← Real.exp_add] at hfin
  refine le_trans hfin (Real.exp_le_exp.mpr (le_of_eq ?_))
  rw [hθ]; field_simp; ring
