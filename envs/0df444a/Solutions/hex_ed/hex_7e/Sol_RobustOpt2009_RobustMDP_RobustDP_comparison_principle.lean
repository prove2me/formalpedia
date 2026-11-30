-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.comparison_principle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:40:45.485692+00:00
-- url     : https://prove2.me/submissions/6b4fba46-f6e7-498a-904f-2f832847c604

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_66.hex_b4.Thm_RobustOpt2009_RobustMDP_RobustDP_bellman_monotone_nonexpansive

open RobustOpt2009.RobustMDP

lemma RDPCP.rv_lt {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : t < N) :
    Robust.robustValue M t = fun i => ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) := by
  rw [Robust.robustValue, dif_pos h]

lemma RDPCP.rv_ge {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.robustValue M t = M.terminal := by
  rw [Robust.robustValue, dif_neg h]

open RDPCP in
theorem solution {n m N : ℕ} (M : Robust.Model n m N) (w : ℕ → Fin n → ℝ) :
    ((∀ t, N ≤ t → ∀ i, w t i ≤ M.terminal i) →
      (∀ (t : ℕ) (h : t < N) (i : Fin n),
        w t i ≤ ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (w (t + 1))) →
      ∀ (t : ℕ) (i : Fin n), w t i ≤ Robust.robustValue M t i) ∧
    ((∀ t, N ≤ t → ∀ i, M.terminal i ≤ w t i) →
      (∀ (t : ℕ) (h : t < N) (i : Fin n),
        (⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (w (t + 1))) ≤ w t i) →
      ∀ (t : ℕ) (i : Fin n), Robust.robustValue M t i ≤ w t i) := by
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · constructor
    · intro hT hrec t i
      by_cases h : t < N
      · rw [rv_lt M t h]
        simpa [Real.iInf_of_isEmpty] using hrec t h i
      · rw [rv_ge M t h]; exact hT t (by omega) i
    · intro hT hrec t i
      by_cases h : t < N
      · rw [rv_lt M t h]
        simpa [Real.iInf_of_isEmpty] using hrec t h i
      · rw [rv_ge M t h]; exact hT t (by omega) i
  constructor
  · intro hT hrec
    have key : ∀ k t, N ≤ t + k → ∀ i, w t i ≤ Robust.robustValue M t i := by
      intro k
      induction k with
      | zero => intro t ht i; rw [rv_ge M t (by omega)]; exact hT t (by omega) i
      | succ k ih =>
        intro t ht i
        by_cases h : t < N
        · rw [rv_lt M t h]
          exact (hrec t h i).trans ((RobustDP.bellman_monotone_nonexpansive M ⟨t, h⟩ _ _).1
            (fun j => ih (t + 1) (by omega) j) i)
        · rw [rv_ge M t h]; exact hT t (by omega) i
    exact fun t i => key N t (by omega) i
  · intro hT hrec
    have key : ∀ k t, N ≤ t + k → ∀ i, Robust.robustValue M t i ≤ w t i := by
      intro k
      induction k with
      | zero => intro t ht i; rw [rv_ge M t (by omega)]; exact hT t (by omega) i
      | succ k ih =>
        intro t ht i
        by_cases h : t < N
        · rw [rv_lt M t h]
          exact ((RobustDP.bellman_monotone_nonexpansive M ⟨t, h⟩ _ _).1
            (fun j => ih (t + 1) (by omega) j) i).trans (hrec t h i)
        · rw [rv_ge M t h]; exact hT t (by omega) i
    exact fun t i => key N t (by omega) i
