-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.prodExcept_symm_mul_except2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:10:12.982003+00:00
-- url     : https://prove2.me/submissions/73cb3b5d-274a-4323-afdf-19ed9587aae3

import Mathlib.Tactic
import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem solution (x : Nat → Int) (i j : Nat) (hij : i < j) :
    ∀ n : Nat, 1 ≤ i → j ≤ n → prodExcept x j n = x i * prodExcept2 x i j n := by
  intro n0 hi1 hjn0
  have M : ∀ n, n < i → n < j → prod1 x n = prodExcept2 x i j n := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro h1 h2
      simp only [prod1, prodExcept2]
      have hc : ¬ (n + 1 = i ∨ n + 1 = j) := by omega
      rw [if_neg hc, ih (by omega) (by omega)]
  have L : ∀ n, i ≤ n → n < j → prod1 x n = x i * prodExcept2 x i j n := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro h1 h2
      simp only [prod1, prodExcept2]
      have hc : ¬ (n + 1 = j) := by omega
      by_cases hi : i ≤ n
      · have hc' : ¬ (n + 1 = i ∨ n + 1 = j) := by omega
        rw [if_neg hc', ih hi (by omega)]; ring
      · have hi' : i = n + 1 := by omega
        have hc' : (n + 1 = i ∨ n + 1 = j) := Or.inl hi'.symm
        rw [if_pos hc', mul_one, M n (by omega) (by omega)]
        rw [← hi']; ring
  have A : ∀ n, n < j → prodExcept x j n = prod1 x n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro h
      simp only [prod1, prodExcept]
      rw [if_neg (by omega), ih (by omega)]
  revert hjn0
  induction n0 with
  | zero => intro hjn0; omega
  | succ n ih =>
    intro hjn0
    simp only [prodExcept, prodExcept2]
    by_cases h : j ≤ n
    · have hc : ¬ (n + 1 = i ∨ n + 1 = j) := by omega
      rw [if_neg hc, if_neg (by omega), ih h]; ring
    · have hj : j = n + 1 := by omega
      rw [if_pos hj.symm, if_pos (Or.inr hj.symm), mul_one, mul_one, A n (by omega), L n (by omega) (by omega)]
