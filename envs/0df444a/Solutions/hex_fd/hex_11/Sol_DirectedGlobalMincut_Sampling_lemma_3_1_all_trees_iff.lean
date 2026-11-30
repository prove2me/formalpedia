-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.lemma_3_1_all_trees_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:45:59.911243+00:00
-- url     : https://prove2.me/submissions/c211b538-5544-4b1e-b217-60bddd7301dd

import Mathlib
import Theorems.hex_39.hex_e2.Thm_DirectedGlobalMincut_Sampling_lemma_3_1_existence
import Theorems.hex_87.hex_d8.Thm_DirectedGlobalMincut_Sampling_feasible_projection_iff
import Theorems.hex_c2.hex_83.Thm_DirectedGlobalMincut_Sampling_claim_4_2_all_trees_iff

open Classical
open DirectedGlobalMincut.Sampling

namespace L31A

variable {n m : ℕ}

theorem back (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (q : Fin m → ℝ) (hq : ∀ e, 0 ≤ q e) (k : ℕ) (c : Fin k → ℝ) (f : Fin k → Fin m → ℕ)
    (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∑ i, c i = 1)
    (hf : ∀ i, ∑ e, f i e = n - 1 ∧
        ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + (f i e : ℝ)) S)
    (hle : ∀ e, ∑ i, c i * (f i e : ℝ) ≤ q e) :
    ∃ g, FeasibleFlow (warmNetwork G r T q) g := by
  set h : Fin m → ℝ := fun e => ∑ i, c i * (f i e : ℝ) with hh
  have h0 : ∀ e, 0 ≤ h e := fun e => Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i) (by positivity)
  have htot : ∑ e, h e = (n : ℝ) - 1 := by
    simp only [hh]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have : ∀ i, (∑ e, (f i e : ℝ)) = (n : ℝ) - 1 := fun i => by
      rw [← Nat.cast_sum, (hf i).1, Nat.cast_sub (Fin.pos r), Nat.cast_one]
    simp_rw [this, ← Finset.sum_mul, hc1, one_mul]
  have hcut : ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S := by
    intro S hS
    rw [show cutWeight G (fun e => incidence T e + h e) S =
        ∑ i, c i * cutWeight G (fun e => incidence T e + (f i e : ℝ)) S from ?_]
    · calc (2 : ℝ) = ∑ i, c i * 2 := by rw [← Finset.sum_mul, hc1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((hf i).2 S hS) (hc0 i)
    · simp only [cutWeight, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro e _
      simp only [hh, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hc1, one_mul]
  obtain ⟨g, hg, -⟩ := (feasible_projection_iff G r T hT q hq h).2 ⟨h0, hle, htot, hcut⟩
  exact ⟨g, hg⟩

end L31A

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ)
    (hq : ∀ e, 0 ≤ q e) (hT : ∃ T, IsTree G r T) :
    Dominates G r q ↔ ∀ T, IsTree G r T →
      ∃ (k : ℕ) (c : Fin k → ℝ) (f : Fin k → Fin m → ℕ), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
        (∀ i, ∑ e, f i e = n - 1 ∧
          ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + (f i e : ℝ)) S) ∧
        ∀ e, ∑ i, c i * (f i e : ℝ) ≤ q e := by
  constructor
  · intro hd T hT'
    exact lemma_3_1_existence G r T hT' q hd
  · intro hall
    apply (claim_4_2_all_trees_iff G r q hq hT).2
    intro T hT'
    obtain ⟨k, c, f, hc0, hc1, hf, hle⟩ := hall T hT'
    exact L31A.back G r T hT' q hq k c f hc0 hc1 hf hle
