-- Prove2me | Theorems.hex_3a.hex_cc.Thm_MounirSy_DenseSidonSmallGaps
-- name    : MounirSy.DenseSidonSmallGaps
-- status  : Proved
-- author  : @NeedMoCompute
-- created : 2026-12-19T15:26:20.146676+00:00
-- url     : https://prove2.me/theorems/3acc775b-cf07-51fc-8ba1-949b18d01e9c
-- title:
--   Dense Sidon sets with maximum gap smaller than any fixed multiple of k^(3/2)
-- statement:
--   For each $\varepsilon>0$ and every sufficiently large prime $p$, there is a set $A$ of $k=p-1$ integers in $[0,k^2)$ whose positive differences are all distinct and whose consecutive gaps are all smaller than $\varepsilon k^{3/2}$. This disproves [Carter, O’Bryant and Tao, Conjecture 7.4](https://arxiv.org/pdf/2610.36207v2#page=26) at $\gamma=1$ and $b=0$.
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/v1.7.0/results/017-sidon-gaps/SmallGaps.lean#L3089

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card

theorem MounirSy.DenseSidonSmallGaps :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime →
      ∃ A : Finset ℕ, A.card = p-1 ∧ (∀ x ∈ A, x < A.card^2) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≠ b → a+d=c+b → a=c ∧ b=d) ∧
      ∀ a ∈ A, ∀ b ∈ A, a < b → (∀ x ∈ A, x ≤ a ∨ b ≤ x) →
        (b:ℝ)-a < ε * A.card * Real.sqrt (A.card:ℝ) := by sorry
