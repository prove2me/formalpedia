-- Prove2me | Theorems.hex_36.hex_86.Thm_BalanceResults_one_third_two_thirds_degree_seven
-- name    : BalanceResults.one_third_two_thirds_degree_seven
-- status  : Open
-- author  : @Zhenhao Liu
-- created : 2026-11-29T16:52:44.344149+00:00
-- url     : https://prove2.me/theorems/3686acce-0b29-5e06-b587-5bac5e43e92e
-- title:
--   The 1/3–2/3 conjecture for posets of incomparability degree at most seven
-- statement:
--   Let $P$ be a finite partially ordered set that is not a chain. Suppose each element is incomparable with at most seven elements. Then there are elements $x,y$ such that in a uniformly random linear extension of $P$, the probability that $x$ precedes $y$ belongs to the closed interval $[1/3,2/3]$.
-- source:
--   Degree-seven specialization of the Prove2Me 1/3–2/3 conjecture, https://prove2.me/theorems/52aca793-5aeb-48cf-8a58-9226614f4509. The bound on incomparability degree is an additional hypothesis. Proof by the TheoremOS native team, local solution commit 9df7d5fb4ed5081d49a76c43d07d56accfe8fd16.

import Mathlib

theorem BalanceResults.one_third_two_thirds_degree_seven (P : Type) [Fintype P] [PartialOrder P]
    (hNotTotal : ¬ ∀ x y : P, x ≤ y ∨ y ≤ x)
    (hThin : ∀ x : P, { y : P | ¬ x ≤ y ∧ ¬ y ≤ x }.ncard ≤ 7) :
    ∃ x y : P,
      (({ e ∈ ({ e : P ≃ Fin (Fintype.card P) | Monotone e } : Set (P ≃ Fin (Fintype.card P))) | e x < e y }.ncard : ℚ) /
        (({ e : P ≃ Fin (Fintype.card P) | Monotone e } : Set (P ≃ Fin (Fintype.card P)))).ncard) ∈ Set.Icc (1 / 3 : ℚ) (2 / 3) := by sorry
