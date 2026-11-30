-- Prove2me | Theorems.hex_09.hex_aa.Thm_ProportionalGroupDivision_Main_det_partial_coloring
-- name    : ProportionalGroupDivision.Main.det_partial_coloring
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-28T02:29:42.544164+00:00
-- url     : https://prove2.me/theorems/09aa5974-9911-571a-a77a-2823f26c703e
-- title:
--   Deterministic partial coloring (existence, Lovett–Meka / Levy–Ramadas–Rothvoss)
-- statement:
--   This is an existence form of the partial coloring lemma of Lovett and Meka, with explicit constants, in the deterministic form of Levy, Ramadas and Rothvoss.
--
--   Let $A\in\mathbb R^{N\times m}$ be a real matrix with rows $A_1,\dots,A_N$, let $J\subseteq[m]$ be a set of *active* coordinates with $|J|\ge 64$, and write $\|A_i|_J\|_2=\big(\sum_{g\in J}A_{i,g}^2\big)^{1/2}$ for the Euclidean norm of row $i$ restricted to $J$. Let $\lambda_1,\dots,\lambda_N\ge0$ be thresholds satisfying the entropy condition
--
--   $$\sum_{i\,:\,\|A_i|_J\|_2\neq0} e^{-\lambda_i^2/16}\;\le\;\frac{|J|}{64}.$$
--
--   Then for every point $x\in[0,1]^m$ there is a point $x'\in[0,1]^m$ such that
--
--   1. $x'_g=x_g$ for every $g\notin J$;
--   2. $|\langle A_i,x'-x\rangle|\le 20\,\lambda_i\,\|A_i|_J\|_2$ for every row $i$;
--   3. at most $|J|/2$ coordinates $g\in J$ of $x'$ are fractional, i.e. satisfy $x'_g\notin\{0,1\}$.
--
--   The lemma is the rounding step behind the Top-down Beck–Fiala bound (Theorem 6): starting from a fractional point, it fixes half of the remaining fractional coordinates exactly at $0$ or $1$ while each row moves by at most a constant times its threshold, measured in the norm of the row on the coordinates still in play.
--
--   **Formalization Note.** Rows that vanish on $J$ are left out of the entropy sum; their constraint holds trivially because $x'$ agrees with $x$ outside $J$. The constants $16$, $64$ and $20$ are a conservative two-sided version of [LRR17, Theorem 1] (which has $\sum e^{-\lambda_i^2/16}\le n/32$, one-sided bound $8\lambda_i$, in $[-1,1]$ coordinates).
-- source:
--   Shekhovtsov–Sokolov–Cherniavskii–Kupavskii, STOC 2027 submission #606, p. 20, Corollary 20 (existence part, used in the proof of Theorem 6/22, pp. 20–21); constants from A. Levy, H. Ramadas, T. Rothvoss, Deterministic Discrepancy Minimization via the Multiplicative Weight Update Method, IPCO 2017, arXiv:1611.08752, Theorem 1 and Section 2 (pp. 4–6), applied to the vectors ±A_i|_J/‖A_i|_J‖₂ in the coordinates 2x−1.

import Mathlib
open scoped BigOperators

namespace ProportionalGroupDivision.Main
theorem det_partial_coloring (N m : ℕ) (A : Matrix (Fin N) (Fin m) ℝ) (J : Finset (Fin m))
    (hJ : 64 ≤ J.card) (lam : Fin N → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (hent : ∑ i ∈ Finset.univ.filter (fun i => ∑ g ∈ J, A i g ^ 2 ≠ 0),
      Real.exp (-(lam i) ^ 2 / 16) ≤ (J.card : ℝ) / 64)
    (x : Fin m → ℝ) (hx : ∀ g, x g ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x' : Fin m → ℝ, (∀ g, x' g ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ g, g ∉ J → x' g = x g) ∧
      (∀ i, |∑ g, A i g * (x' g - x g)| ≤ 20 * lam i * Real.sqrt (∑ g ∈ J, A i g ^ 2)) ∧
      ((J.filter (fun g => x' g ≠ 0 ∧ x' g ≠ 1)).card : ℝ) ≤ (J.card : ℝ) / 2 := by sorry
end ProportionalGroupDivision.Main
