-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.stationary_value_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:16:49.518761+00:00
-- url     : https://prove2.me/submissions/c6936a98-df7c-4ab5-9eb6-5b7ce8e0196b

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_66.hex_b4.Thm_RobustOpt2009_RobustMDP_RobustDP_bellman_monotone_nonexpansive

open RobustOpt2009.RobustMDP

lemma RDPSV.rv_lt {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : t < N) :
    Robust.robustValue M t = fun i => ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) := by
  rw [Robust.robustValue, dif_pos h]

lemma RDPSV.rv_ge {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.robustValue M t = M.terminal := by
  rw [Robust.robustValue, dif_neg h]

open RDPSV in
theorem solution {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (hc : ∀ t s : Fin N, M.cost t = M.cost s) (hr : ∀ t s : Fin N, M.rows t = M.rows s) :
    ((∀ (t : Fin N) (i : Fin n),
        (⨅ a : Fin m, Robust.actionValue M t i a M.terminal) ≤ M.terminal i) →
      ∀ (t : ℕ) (i : Fin n), Robust.robustValue M t i ≤ Robust.robustValue M (t + 1) i) ∧
    ((∀ (t : Fin N) (i : Fin n),
        M.terminal i ≤ ⨅ a : Fin m, Robust.actionValue M t i a M.terminal) →
      ∀ (t : ℕ) (i : Fin n), Robust.robustValue M (t + 1) i ≤ Robust.robustValue M t i) := by
  have hav : ∀ (t s : Fin N) i a v, Robust.actionValue M t i a v = Robust.actionValue M s i a v := by
    intro t s i a v
    simp only [Robust.actionValue, hc t s, hr t s]
  have mono := fun (t : Fin N) v w => (RobustDP.bellman_monotone_nonexpansive M t v w).1
  constructor
  · intro hsup
    have key : ∀ k t, N ≤ t + k → ∀ i, Robust.robustValue M t i ≤ Robust.robustValue M (t + 1) i := by
      intro k
      induction k with
      | zero => intro t ht i; rw [rv_ge M t (by omega), rv_ge M (t + 1) (by omega)]
      | succ k ih =>
        intro t ht i
        by_cases h : t < N
        · by_cases h1 : t + 1 < N
          · have e1 : Robust.robustValue M t i =
                ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) :=
              congrFun (rv_lt M t h) i
            have e2 : Robust.robustValue M (t + 1) i =
                ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1 + 1)) := by
              rw [congrFun (rv_lt M (t + 1) h1) i]
              exact iInf_congr fun a => hav _ _ i a _
            rw [e1, e2]
            exact mono ⟨t, h⟩ _ _ (fun j => ih (t + 1) (by omega) j) i
          · have e1 : Robust.robustValue M t i =
                ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a M.terminal := by
              rw [congrFun (rv_lt M t h) i, rv_ge M (t + 1) h1]
            rw [e1, rv_ge M (t + 1) h1]
            exact hsup ⟨t, h⟩ i
        · rw [rv_ge M t h, rv_ge M (t + 1) (by omega)]
    exact fun t i => key N t (by omega) i
  · intro hsub
    have key : ∀ k t, N ≤ t + k → ∀ i, Robust.robustValue M (t + 1) i ≤ Robust.robustValue M t i := by
      intro k
      induction k with
      | zero => intro t ht i; rw [rv_ge M t (by omega), rv_ge M (t + 1) (by omega)]
      | succ k ih =>
        intro t ht i
        by_cases h : t < N
        · by_cases h1 : t + 1 < N
          · have e1 : Robust.robustValue M t i =
                ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) :=
              congrFun (rv_lt M t h) i
            have e2 : Robust.robustValue M (t + 1) i =
                ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1 + 1)) := by
              rw [congrFun (rv_lt M (t + 1) h1) i]
              exact iInf_congr fun a => hav _ _ i a _
            rw [e1, e2]
            exact mono ⟨t, h⟩ _ _ (fun j => ih (t + 1) (by omega) j) i
          · have e1 : Robust.robustValue M t i =
                ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a M.terminal := by
              rw [congrFun (rv_lt M t h) i, rv_ge M (t + 1) h1]
            rw [e1, rv_ge M (t + 1) h1]
            exact hsub ⟨t, h⟩ i
        · rw [rv_ge M t h, rv_ge M (t + 1) (by omega)]
    exact fun t i => key N t (by omega) i
