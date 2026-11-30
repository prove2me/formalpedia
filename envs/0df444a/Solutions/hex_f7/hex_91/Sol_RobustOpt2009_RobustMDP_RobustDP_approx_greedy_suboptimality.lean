-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.approx_greedy_suboptimality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:27:13.433562+00:00
-- url     : https://prove2.me/submissions/4adcd5d0-a59b-4338-8061-7d49d75e175d

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_66.hex_b4.Thm_RobustOpt2009_RobustMDP_RobustDP_bellman_monotone_nonexpansive
import Theorems.hex_0d.hex_35.Thm_RobustOpt2009_RobustMDP_RobustDP_robust_value_vs_policy_value

open RobustOpt2009.RobustMDP

lemma RDPAG.rv_lt {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : t < N) :
    Robust.robustValue M t = fun i => ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) := by
  rw [Robust.robustValue, dif_pos h]

lemma RDPAG.rv_ge {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.robustValue M t = M.terminal := by
  rw [Robust.robustValue, dif_neg h]

lemma RDPAG.pv_lt {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : t < N) :
    Robust.policyValue M u t = fun i => Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (Robust.policyValue M u (t + 1)) := by
  rw [Robust.policyValue, dif_pos h]

lemma RDPAG.pv_ge {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.policyValue M u t = M.terminal := by
  rw [Robust.policyValue, dif_neg h]

open RDPAG in
theorem solution {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (u : Robust.Control n m N) (ε : ℝ)
    (hu : ∀ (t : Fin N) (i : Fin n) (a : Fin m),
      Robust.actionValue M t i (u t i) (Robust.robustValue M (t.val + 1)) ≤
        Robust.actionValue M t i a (Robust.robustValue M (t.val + 1)) + ε) :
    ∀ (t : ℕ) (i : Fin n),
      Robust.robustValue M t i ≤ Robust.policyValue M u t i ∧
      Robust.policyValue M u t i ≤ Robust.robustValue M t i + ((N - t : ℕ) : ℝ) * ε := by
  have hlow := (RobustDP.robust_value_vs_policy_value M).1 u
  have key : ∀ k t, N ≤ t + k → ∀ i : Fin n,
      Robust.policyValue M u t i ≤ Robust.robustValue M t i + ((N - t : ℕ) : ℝ) * ε := by
    intro k
    induction k with
    | zero =>
      intro t ht i
      rw [pv_ge M u t (by omega), rv_ge M t (by omega), show N - t = 0 by omega]; simp
    | succ k ih =>
      intro t ht i
      by_cases h : t < N
      · have hN : ((N - t : ℕ) : ℝ) = ((N - (t + 1) : ℕ) : ℝ) + 1 := by
          rw [show N - t = N - (t + 1) + 1 by omega]; push_cast; ring
        have habs : ∀ j, |Robust.policyValue M u (t + 1) j - Robust.robustValue M (t + 1) j| ≤
            ((N - (t + 1) : ℕ) : ℝ) * ε := by
          intro j
          rw [abs_of_nonneg (sub_nonneg.mpr (hlow (t + 1) j))]
          linarith [ih (t + 1) (by omega) j]
        have hQ := (RobustDP.bellman_monotone_nonexpansive M ⟨t, h⟩ (Robust.policyValue M u (t + 1))
          (Robust.robustValue M (t + 1))).2.2 _ habs i (u ⟨t, h⟩ i)
        have hQ' := (abs_le.mp hQ).2
        rw [pv_lt M u t h, rv_lt M t h]
        show Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (Robust.policyValue M u (t + 1)) ≤
          (⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1))) +
            ((N - t : ℕ) : ℝ) * ε
        have hmin : Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (Robust.robustValue M (t + 1)) - ε ≤
            ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) :=
          le_ciInf fun a => by linarith [hu ⟨t, h⟩ i a]
        rw [hN]
        linarith
      · rw [pv_ge M u t h, rv_ge M t h, show N - t = 0 by omega]; simp
  exact fun t i => ⟨hlow t i, key N t (by omega) i⟩
