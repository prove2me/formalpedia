-- Prove2me | Theorems.hex_0f.hex_a6.Thm_Erdos406_runs_finite
-- name    : Erdos406.runs_finite
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-11-28T13:30:40.778571+00:00
-- url     : https://prove2.me/theorems/0fa6c7aa-1d47-5efd-8204-e5a1d0958a1c
-- title:
--   Finitely many exceptional powers of 2 with a bounded number of ternary 1-blocks
-- statement:
--   Let $S_R$ be the set of natural numbers $n$ such that $2^n$ is a power of two, the ternary expansion of $2^n$ uses only the digits $0$ and $1$, and this expansion has at most $R$ maximal blocks of consecutive digits equal to $1$:
--   $$
--   S_R=\{n\in\mathbb N : 2^n\ \text{has ternary digits in }\{0,1\}\ \text{and at most }R\text{ maximal blocks of }1\text{s}\}.
--   $$
--   The theorem asserts that $S_R$ is finite for every fixed $R\ge 0$.
--
--   The finiteness is a consequence of the theory of $S$-unit equations. If the maximal blocks of $1$s occupy the position intervals $[a_j,b_j]$, $1\le j\le R$, then
--   $$
--   2^n=\sum_{j=1}^{R}\sum_{i=a_j}^{b_j}3^i,
--   \qquad\text{hence}\qquad
--   2^{n+1}=\sum_{j=1}^{R}\bigl(3^{b_j+1}-3^{a_j}\bigr).
--   $$
--   This is an equation $x_0+x_1+\cdots+x_{2R}=0$ among $2R+1$ powers of $2$ and $3$, i.e. among $S$-units for $S=\{2,3\}$. The exponents $a_j$ and $b_j+1$ are pairwise distinct (distinct maximal blocks are separated by at least one $0$), so no nonempty proper subsum vanishes, by uniqueness of the ternary expansion. Evertse's theorem on non-degenerate solutions of $S$-unit equations therefore gives only finitely many solutions, and each exceptional $n$ determines one of them.
--
--   **Formalization Note** The block count is `Erdos406.oneRunCount (Nat.digits 3 n)`; the $S$-unit equation is the argument of the natural language statement, not part of the Lean type.
-- source:
--   J.-H. Evertse, On sums of S-units and linear recurrences, Compositio Mathematica 53 (1984), 225-244, Theorem 1 and Corollary 1 (pp. 227-228), applied to the S-unit equation 2^(n+1) = sum_j (3^(b_j+1) - 3^(a_j)) with S = {2,3}; Erdős Problem 406, https://www.erdosproblems.com/406.

import Mathlib
import Definitions.hex_a6.hex_7b.Def_Erdos406Runs

namespace Erdos406

theorem runs_finite (R : ℕ) :
    { n : ℕ | n.isPowerOfTwo ∧ Nat.digits 3 n ⊆ [0, 1] ∧
      oneRunCount (Nat.digits 3 n) ≤ R }.Finite := by
  sorry

end Erdos406
