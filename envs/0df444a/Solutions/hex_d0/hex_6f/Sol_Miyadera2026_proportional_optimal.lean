-- Prove2me | solution 1 for Miyadera2026.proportional_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:15:51.025155+00:00
-- url     : https://prove2.me/submissions/cf98f2d9-e3d9-48fc-8f6d-1e85dbc16b82

import Theorems.hex_57.hex_23.Thm_Miyadera2026_W_sign
import Theorems.hex_05.hex_50.Thm_Miyadera2026_symmetries
import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset Miyadera2026

private noncomputable def scoreAt (w : ℕ → ℝ) (n : ℕ) (i : Fin n) (b : Bool) : ℝ :=
  ∑ e ∈ keys n, if b = e i then w (surplus e).toNat else 0

private theorem score_eq_sum_scoreAt (w : ℕ → ℝ) (n : ℕ) (s : Fin n → Bool) :
    score w n s = ∑ i, scoreAt w n i (s i) := by
  classical
  unfold score scoreAt
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [← Finset.sum_boole, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

private theorem scoreAt_difference (w : ℕ → ℝ) (n : ℕ) (i : Fin n) :
    scoreAt w n i true - scoreAt w n i false = Dw w n i := by
  rw [scoreAt, scoreAt, ← Finset.sum_sub_distrib, Dw]
  apply Finset.sum_congr rfl
  intro e _
  cases e i <;> simp [sgn]

private theorem best_by_sign (w : ℕ → ℝ) (n : ℕ) (s : Fin n → Bool)
    (hs : ∀ i, (s i = true → 0 < Dw w n i) ∧ (s i = false → Dw w n i < 0)) :
    IsUniqueOptimal w n s := by
  intro t ht
  rw [score_eq_sum_scoreAt, score_eq_sum_scoreAt]
  have step (i : Fin n) (hi : t i ≠ s i) : scoreAt w n i (t i) < scoreAt w n i (s i) := by
    have heq := scoreAt_difference w n i
    cases hti : t i <;> cases hsi : s i
    · exact (hi (hti.trans hsi.symm)).elim
    · linarith [(hs i).1 hsi]
    · linarith [(hs i).2 hsi]
    · exact (hi (hti.trans hsi.symm)).elim
  have ex : ∃ i, t i ≠ s i := by
    by_contra! h
    exact ht (funext h)
  obtain ⟨i, hi⟩ := ex
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ i, step i hi⟩
  by_cases hj : t j = s j
  · rw [hj]
  · exact (step j hj).le

private theorem proportional_of_sign (n : ℕ)
    (hsym : ∀ i : Fin n, 2 * ∑ ε ∈ keys n, surplus ε * sgn (ε i) = W n i)
    (hs : ∀ i : Fin n,
      ((i.val = 2 ∨ i.val + 3 = n) → W n i < 0) ∧
      (¬ (i.val = 2 ∨ i.val + 3 = n) → 0 < W n i)) :
    IsUniqueOptimal (fun d => (d : ℝ)) n (pattern n) := by
  apply best_by_sign
  intro i
  have heq : 2 * Dw (fun d => (d : ℝ)) n i = (W n i : ℝ) := by
    have hcast : (2 : ℝ) * ∑ e ∈ keys n, ((surplus e : ℝ) * (sgn (e i) : ℝ)) = (W n i : ℝ) := by
      exact_mod_cast hsym i
    rw [← hcast, Dw]
    congr 1
    apply Finset.sum_congr rfl
    intro e he
    have hpos := (mem_filter.mp he).2
    change 0 < surplus e at hpos
    have hc : ((surplus e).toNat : ℝ) = (surplus e : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (le_of_lt hpos)
    rw [hc]
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have hpat : ¬ (i.val = 2 ∨ i.val + 3 = n) := by simpa [pattern] using hi
    have hpos : (0 : ℝ) < (W n i : ℝ) := by exact_mod_cast (hs i).2 hpat
    linarith
  · have hpat : i.val = 2 ∨ i.val + 3 = n := by
      simp [pattern] at hi
      tauto
    have hneg : (W n i : ℝ) < 0 := by exact_mod_cast (hs i).1 hpat
    linarith


theorem solution (n : ℕ) (hn : 7 ≤ n) :
    IsUniqueOptimal (fun d => (d : ℝ)) n (pattern n) :=
  proportional_of_sign n (symmetries n).2.2.2 (W_sign n hn)
