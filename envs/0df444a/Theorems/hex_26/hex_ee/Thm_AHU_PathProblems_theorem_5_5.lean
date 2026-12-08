-- Prove2me | Theorems.hex_26.hex_ee.Thm_AHU_PathProblems_theorem_5_5
-- name    : AHU.PathProblems.theorem_5_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:55:15.917492+00:00
-- url     : https://prove2.me/theorems/26eef89e-1dc7-5fe4-b1a7-f2fca7fb7cf4
-- title:
--   Theorem 5.5 — Algorithm 5.5 computes every $c(v_i,v_j)$ over a closed semiring with $O(n^3)$ operations
-- statement:
--   There is a constant $C$ such that the following holds for every closed semiring $S$, every $n\ge0$, every directed graph $G=(V,E)$ with $V=\{v_1,\dots,v_n\}$ and every labeling $l:V\times V\to S$ with $l(v_i,v_j)=0$ when $(v_i,v_j)\notin E$:
--   * Algorithm 5.5 (as printed) outputs $c(v_i,v_j)$, the sum of the labels of all paths from $v_i$ to $v_j$, for all $1\le i,j\le n$;
--   * the number of $+$, $\cdot$ and $*$ operations from the semiring that it performs is at most $C\,n^3$.
--
--   This is the book's "Algorithm 5.5 uses $O(n^3)$ $+$, $\cdot$, and $*$ operations from the semiring and computes $c(v_i,v_j)$ for $1\le i,j\le n$".
--
--   Differences from the source:
--   - encoding: closed semiring (S, +, ·, 0, 1) with properties 1–5; countable sums of sequences a₁ + a₂ + ⋯ → Mathlib Semiring S with a countable-sum operation csum over countable index types and IsClosedSemiring (idempotent +, finite sums agree, reindexing along surjections, block associativity, two-sided distributivity over csum); reason: properties 1–3 are Semiring plus idempotence; a sum over a countable type is a sum of a sequence after reindexing, so the fields are exactly properties 4–5
--   - encoding: vertices v₁, …, v_n → Fin n (v_i ↦ i − 1); reason: 0-based indices
--   - encoding: directed graph G = (V, E) with labeling l : V × V → S, l(v_i, v_j) = 0 off E → edge relation E : Fin n → Fin n → Prop, l : Fin n → Fin n → S, hypothesis ∀ i j, ¬E i j → l i j = 0; paths as vertex lists, c(v, w) as csum over the countable type of paths of E from v to w; reason: the book's input and definitions of path label and cost (p. 197); self-loops allowed
--   - encoding: uses O(n³) +, ·, and * operations → ∃ C : ℕ, stated before the semiring, graph and labeling, with operation count ≤ C · n³ for every n (the count is that of the program as printed: one per +, ·, * executed); reason: O-notation with a constant uniform over all inputs; the count is n + 4n³, so the bound holds at every n including n = 0
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 5.5, p. 198

import Mathlib
import Definitions.hex_7a.hex_bd.Def_AHU_PathProblems_ClosedSemiring
import Definitions.hex_0c.hex_4c.Def_AHU_PathProblems_DiPath
import Definitions.hex_ad.hex_ee.Def_AHU_PathProblems_PathCost
import Definitions.hex_a0.hex_d3.Def_AHU_PathProblems_Algorithm55

namespace AHU.PathProblems

universe u

/-- **Theorem 5.5 (AHU 1974, p. 198).** Algorithm 5.5 uses `O(n³)` `+`, `·` and `*` operations
from the semiring and computes `c(v_i, v_j)` for `1 ≤ i, j ≤ n`.

There is one constant `C` such that for every closed semiring `S`, every `n`, every directed
graph `E` on `v₁, …, v_n` and every labeling `l` with `l(v_i, v_j) = 0` off `E`, the output of
Algorithm 5.5 is `c(v_i, v_j)` for all `i, j` and the number of `+`, `·`, `*` operations it
performs is at most `C · n³`. -/
theorem theorem_5_5 : ∃ C : ℕ, ∀ (S : Type u) [Semiring S] [CountableSum S],
    IsClosedSemiring S → ∀ (n : ℕ) (E : Fin n → Fin n → Prop) (l : Fin n → Fin n → S),
      (∀ i j, ¬ E i j → l i j = 0) →
        (∀ i j, alg55Output n l i j = pathCost E l i j) ∧ alg55Ops n l ≤ C * n ^ 3 := by sorry

end AHU.PathProblems
