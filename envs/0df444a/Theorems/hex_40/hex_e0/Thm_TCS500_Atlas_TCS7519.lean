-- Prove2me | Theorems.hex_40.hex_e0.Thm_TCS500_Atlas_TCS7519
-- name    : TCS500.Atlas.TCS7519
-- status  : Disproved
-- author  : @vasek rozhon
-- created : 2026-12-08T04:41:07.840125+00:00
-- url     : https://prove2.me/theorems/40e08d38-daec-5322-910c-38e4789404cc
-- title:
--   Erdős's distinct subset sums conjecture (TCS-7519)
-- statement:
--   Does there exist an absolute real constant $c>0$ such that, for every integer $n\ge1$ and every increasing sequence of positive integers $a_1<\cdots<a_n$ with all $2^n$ subset sums distinct, one has $a_n\ge c\,2^n$?
--
--   For $S\subseteq\{1,\ldots,n\}$, its subset sum is $\sum_{i\in S}a_i$, with the empty sum equal to zero. Distinct subsets must have different sums. The same $c$ must work for every $n$ and every admissible sequence. A refutation must make $a_n/2^n$ arbitrarily small.
--
--   Give a complete Lean-checked proof or refutation of the stated proposition, with all its quantifiers and hypotheses. Verification of finitely many parameter values does not establish the universal assertion.
-- source:
--   TCS-7519, Erdős's distinct subset sums conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7519. Stefan Steinerberger Some Remarks on the Erdős Distinct Subset Sums Problem, Statement, introduction and abstract. https://arxiv.org/abs/2208.12182. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/DistinctSubsetSums/SubsetSumCard.lean (TCS500.DistinctSubsetSums.P).

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Fin.Basic
open scoped BigOperators

theorem TCS500.Atlas.TCS7519 :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (a : Fin (k + 1) → ℕ),
    StrictMono a → (∀ i, 0 < a i) →
    Function.Injective (fun S : Finset (Fin (k + 1)) => ∑ i ∈ S, a i) →
    c * (2 : ℝ) ^ (k + 1) ≤ (a (Fin.last k) : ℝ) := by sorry
