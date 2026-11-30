-- Prove2me | Theorems.hex_12.hex_f9.Thm_MemOracleLB_Optimization_FixedRow_good_event
-- name    : MemOracleLB.Optimization.FixedRow.good_event
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:52:57.327814+00:00
-- url     : https://prove2.me/theorems/12f9ba8c-c7a5-59ed-8dde-6ae8f81c4723
-- title:
--   Good event for Gaussian hidden rows with a fixed public row
-- statement:
--   Let $n=m+1$ and let $A_1,\dots,A_m$ be independent Gaussian vectors in $\mathbb R^n$ with covariance $\tfrac1n I$ (the law `rowLaw m (m+1)`). Let $e_n$ be the last standard basis vector.
--
--   There are absolute constants $C_0\ge 2$ and $N\ge 2$ such that for every $m$ with $m+1\ge N$,
--
--   $$\Pr\bigl[A\notin \mathcal G_{C_0}\bigr]\le 2^{-14},$$
--
--   where $\mathcal G_{C_0}$ (`goodSet C₀ m`) is the event that $\|A_i\|\le 2$ for all $i$ and there is a vector $s$ orthogonal to all $A_i$ with $s_n=1$, $\sqrt n/C_0\le\|s\|\le C_0\sqrt n$, such that every $y$ with $|\langle A_i,y\rangle|\le1$ for all $i$ satisfies $\|y-y_n s\|\le C_0 n^{3/2}$.
--
--   This is the analogue of Lemma 4.1 when the public row $R_n$ is fixed to $e_n$: the vector $s$ is $R^{-1}e_n$ for the matrix $R$ with rows $A_1,\dots,A_m,e_n$, and the last condition follows from $\|R^{-1}\|\le C_0 n$. It makes the bodies $2K_1, 2K_3$ lie in the class $B\subseteq K\subseteq C n^{3/2}B$.
-- source:
--   Vempala, A Nearly Quadratic Lower Bound for Linear Optimization over Convex Bodies in the Membership Oracle Model (STOC 2027 #365), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/365.pdf, Lemma 4.1 (PDF p.19), variant with the last row fixed to e_n

import Mathlib
import Definitions.hex_92.hex_17.Def_MemOracleLB_Optimization_FixedRow

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace MemOracleLB.Optimization.FixedRow

theorem good_event : ∃ C₀ : ℝ, 2 ≤ C₀ ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ m : ℕ, N ≤ m + 1 →
    rowLaw m (m + 1) (goodSet C₀ m)ᶜ ≤ (2 : ℝ≥0∞) ^ (-14 : ℤ) := by sorry

end MemOracleLB.Optimization.FixedRow
