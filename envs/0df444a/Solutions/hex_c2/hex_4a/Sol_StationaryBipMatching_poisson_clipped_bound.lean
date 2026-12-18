-- Prove2me | solution 1 for StationaryBipMatching.poisson_clipped_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:35:32.540511+00:00
-- url     : https://prove2.me/submissions/fc7fb234-79e6-44d6-843f-12dcc53906df

import Theorems.hex_2c.hex_d5.Thm_AvramDividend_Classical_chat06_poisson_count_pgf_general
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem solution {m : ℕ} (r : Fin m → ℝ≥0) (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    1 - Real.exp (-(∑ i, p i * r i)) ≤
      ∫ n : Fin m → ℕ, min 1 (∑ i, p i * (n i : ℝ)) ∂(Measure.pi fun i => poissonMeasure (r i)) := by
  let μ := Measure.pi (fun i => poissonMeasure (r i))
  let f := fun (i : Fin m) (n : ℕ) => (1-p i)^n
  let g := fun (n : Fin m → ℕ) => ∏ i, f i (n i)
  let h := fun (n : Fin m → ℕ) => min 1 (∑ i, p i * n i)
  have hf (i n) : 0 ≤ f i n ∧ f i n ≤ 1 :=
    ⟨pow_nonneg (sub_nonneg.mpr (hp i).2) _, pow_le_one₀ (sub_nonneg.mpr (hp i).2) (by linarith [(hp i).1])⟩
  have bounds (n) : 0 ≤ g n ∧ g n ≤ 1 :=
    ⟨Finset.prod_nonneg (fun i _ => (hf i _).1), Finset.prod_le_one (fun i _ => (hf i _).1) (fun i _ => (hf i _).2)⟩
  have point (n : Fin m → ℕ) (S : Finset (Fin m)) : 1 - ∏ i ∈ S, f i (n i) ≤ ∑ i ∈ S, p i * n i := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      have h₁ := one_add_mul_le_pow (a := -(p i)) (by linarith [(hp i).2]) (n i)
      have h₂ := Finset.prod_le_one (s := S) (fun i _ => (hf i (n i)).1) (fun i _ => (hf i (n i)).2)
      change _ ≤ (1 + -p i) ^ n i at h₁
      simp only [← sub_eq_add_neg] at h₁
      change _ ≤ f i (n i) at h₁
      nlinarith [mul_nonneg (sub_nonneg.mpr (hf i (n i)).2) (sub_nonneg.mpr h₂)]
  have hg : Integrable g μ := (integrable_const (μ := μ) (1:ℝ)).mono'
    Measurable.of_discrete.aestronglyMeasurable (Filter.Eventually.of_forall fun n => by
      rw [Real.norm_of_nonneg (bounds n).1]; exact (bounds n).2)
  have hh : Integrable h μ := (integrable_const (μ := μ) (1:ℝ)).mono'
    Measurable.of_discrete.aestronglyMeasurable (Filter.Eventually.of_forall fun n => by
      rw [Real.norm_of_nonneg (le_min zero_le_one (Finset.sum_nonneg fun i _ => mul_nonneg (hp i).1 (Nat.cast_nonneg (n i))) : 0 ≤ h n)]
      exact min_le_left ..)
  have val : ∫ n, g n ∂μ = Real.exp (-(∑ i, p i * r i)) := by
    rw [show (∫ n, g n ∂μ) = ∏ i, ∫ t, f i t ∂poissonMeasure (r i) from integral_fintype_prod_eq_prod f]
    simp only [f,AvramDividend.Classical.chat06_poisson_count_pgf_general,← Real.exp_sum]
    congr 1
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have cmp := integral_mono ((integrable_const (μ := μ) (1:ℝ)).sub hg) hh
    (fun n => le_min (by dsimp only [Pi.sub_apply]; linarith [(bounds n).1]) (point n Finset.univ))
  simpa [integral_sub (integrable_const (μ := μ) (1:ℝ)) hg,val,h,μ,Pi.sub_def] using cmp
