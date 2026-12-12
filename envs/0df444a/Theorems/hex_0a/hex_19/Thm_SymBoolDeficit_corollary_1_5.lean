-- Prove2me | Theorems.hex_0a.hex_19.Thm_SymBoolDeficit_corollary_1_5
-- name    : SymBoolDeficit.corollary_1_5
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T18:37:38.063137+00:00
-- url     : https://prove2.me/theorems/0a19d843-ef9c-5be0-9afe-d0d5afd66b81
-- title:
--   Corollary 1.5: order of the zero at $z=1$ of $\sum_k\epsilon_k\binom nkz^k$
-- statement:
--   For signs $\epsilon_0,\ldots,\epsilon_n\in\{-1,1\}$ consider the real polynomial
--   $$p_\epsilon(z)=\sum_{k=0}^n\epsilon_k\binom nkz^k .$$
--   The choices $\epsilon_k=(-1)^k$ and $\epsilon_k=-(-1)^k$ give $\pm(1-z)^n$, which vanish to order $n$ at $z=1$.
--
--   **Corollary.** There is an absolute constant $C>0$ such that, for every positive integer $n$ and every sign vector $\epsilon$, if $p_\epsilon\neq\pm(1-z)^n$ then the order of vanishing of $p_\epsilon$ at $z=1$ (its root multiplicity at $1$) is at most
--   $$C\,n^{1/3}(\log n)^{2/3}.$$
--
--   It concerns zeros at one of polynomials with coefficients of exactly binomial size, the case $L=1$ excluded from Erdélyi's theorem.
-- source:
--   X. Sun, C. Wang, *Degree Lower Bounds for Symmetric Boolean Functions: Breaking the Prime-Gap Barrier*, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446v1, Section 1.2, Corollary 1.5

import Mathlib
import Definitions.hex_5b.hex_02.Def_SymBoolDeficit_Profile
open Polynomial Finset

namespace SymBoolDeficit
theorem corollary_1_5 :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℕ → ℤ, (∀ k, k ≤ n → ε k = 1 ∨ ε k = -1) →
      ∀ p : ℝ[X], p = ∑ k ∈ range (n + 1), monomial k ((ε k : ℝ) * (n.choose k : ℝ)) →
      p ≠ (1 - X) ^ n → p ≠ -(1 - X) ^ n →
      (p.rootMultiplicity 1 : ℝ) ≤ C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n ^ (2 / 3 : ℝ) := by sorry
end SymBoolDeficit
