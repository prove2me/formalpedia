-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.repetition_exact
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:12:38.392143+00:00
-- url     : https://prove2.me/submissions/c873c1d4-49a1-4832-8012-0aa9917235e2

import Mathlib

open Classical

theorem solution {α : Type} [Fintype α] (μ : PMF α) (good : α → Prop) (R : ℕ) :
    ∑ x : Fin R → α, (∏ i, (μ (x i)).toReal) * (if ∀ i, ¬ good (x i) then 1 else 0) =
        (1 - ∑ a, (μ a).toReal * (if good a then 1 else 0)) ^ R ∧
    ∀ p : ℝ, p ≤ ∑ a, (μ a).toReal * (if good a then 1 else 0) →
      ∑ x : Fin R → α, (∏ i, (μ (x i)).toReal) * (if ∀ i, ¬ good (x i) then 1 else 0) ≤
        (1 - p) ^ R := by
  have rep : ∑ x : Fin R → α, (∏ i, (μ (x i)).toReal) * (if ∀ i, ¬ good (x i) then 1 else 0) =
      (∑ a, (μ a).toReal * (if ¬ good a then 1 else 0)) ^ R := by
    rw [← Fin.prod_const, Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases h : ∀ i, ¬ good (x i)
    · rw [if_pos h]; exact (Finset.prod_eq_one (fun i _ => by simp [h i])).symm
    · rw [if_neg h]; push Not at h
      obtain ⟨i, hi⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
  have h1 : ∑ a, (μ a).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top μ a)]
    simp [PMF.tsum_coe μ ▸ (tsum_fintype (fun a => μ a)).symm]
  have comp : ∑ a, (μ a).toReal * (if ¬ good a then 1 else 0) =
      1 - ∑ a, (μ a).toReal * (if good a then 1 else 0) := by
    have : ∀ a, (μ a).toReal * (if ¬ good a then 1 else 0) =
        (μ a).toReal - (μ a).toReal * (if good a then 1 else 0) := by
      intro a; by_cases h : good a <;> simp [h]
    simp_rw [this, Finset.sum_sub_distrib, h1]
  have h0 : 0 ≤ ∑ a, (μ a).toReal * (if ¬ good a then 1 else 0) :=
    Finset.sum_nonneg (fun a _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
  refine ⟨by rw [rep, comp], fun p hp => ?_⟩
  rw [rep, comp]
  rw [comp] at h0
  exact pow_le_pow_left₀ h0 (by linarith) R
