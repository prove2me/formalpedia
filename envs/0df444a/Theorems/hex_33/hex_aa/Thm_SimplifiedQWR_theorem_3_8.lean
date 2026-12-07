-- Prove2me | Theorems.hex_33.hex_aa.Thm_SimplifiedQWR_theorem_3_8
-- name    : SimplifiedQWR.theorem_3_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:44.652124+00:00
-- url     : https://prove2.me/theorems/33aa60dd-e880-5a4c-b2b9-8f6eee5f5341
-- title:
--   Theorem 3.8: bounded-degree homotopy model of a 2-dimensional simplicial complex (corrected: boundary terms)
-- statement:
--   There are absolute constants $D$ and $K$ such that every finite simplicial complex $X$ of dimension at most $2$ is homotopy equivalent to a simplicial complex $\mathcal X$ in which every vertex lies in at most $D$ simplices and
--
--   $$|\mathcal X|\le K\Bigl(|X(0)|+|X(1)|+\sum_{v\in X(0)}|X_{\ge v}(2)|\max\bigl(1,\log_2|X_{\ge v}(2)|\bigr)\Bigr),$$
--
--   where $|X_{\ge v}(2)|$ is the number of triangles containing $v$. If moreover every vertex of $X$ is adjacent to at most $w\ge2$ vertices, then
--
--   $$|\mathcal X|\le K\bigl(|X(0)|+|X(1)|+|X(2)|\log_2 w\bigr).$$
--
--   The local $\log$ factor is what later becomes the $\log w$ overhead of the weight-reduced code.
--
--   Differences from the source:
--   - correction: |𝒳| = O(Σ_v |X_{≥v}(2)| log |X_{≥v}(2)|) and O(|X(2)| log w) → K(|X(0)| + |X(1)| + Σ_v t_v max(1, log₂ t_v)) and K(|X(0)| + |X(1)| + |X(2)| log₂ w); reason: the printed right-hand sides are 0 for a single vertex or edge (𝒳 is nonempty) and a vertex in exactly one triangle contributes 0; for pure 2-complexes |X(0)| + |X(1)| ≤ 3Σ_v t_v, so the bounds agree with the printed ones up to the constant
--   - encoding: "each vertex is adjacent to ≤ w vertices" with log w → hypothesis 2 ≤ w; reason: for w ≤ 1 there are no triangles and the case is covered by w = 2
--   - reading: "homotopy equivalent", "bounded degree" → homotopy equivalent geometric realizations; every vertex in at most D simplices, D absolute; reason: standard meanings
-- source:
--   Hsieh, Li, Lin, Simplified Quantum Weight Reduction with Optimal Bounds, arXiv:2510.09601v2, Theorem 3.8, eqs. (11)-(12), p. 21

import Mathlib
import Definitions.hex_a3.hex_67.Def_SimplifiedQWR_Complexes

open Matrix
open scoped Classical

namespace SimplifiedQWR

/-- Theorem 3.8 (arXiv:2510.09601v2, p. 21), with the boundary terms repaired. Every finite
simplicial complex `X` of dimension at most `2` is homotopy equivalent to a simplicial complex `𝒳`
of degree at most an absolute `D` with
`|𝒳| ⩽ K (|X(0)| + |X(1)| + ∑_v |X_{⩾v}(2)| max(1, log₂ |X_{⩾v}(2)|))`; if moreover every vertex is
adjacent to at most `w ⩾ 2` vertices, `|𝒳| ⩽ K (|X(0)| + |X(1)| + |X(2)| log₂ w)`. -/
theorem theorem_3_8 :
    ∃ (D : ℕ) (K : ℝ), 0 < K ∧
      ∀ X : SComplex, X.DimLE 2 →
        ∃ 𝒳 : SComplex,
          Nonempty (ContinuousMap.HomotopyEquiv X.Realization 𝒳.Realization) ∧
          (∀ v, 𝒳.vdeg v ≤ D) ∧
          (𝒳.size : ℝ) ≤ K * (((X.cells 0).card : ℝ) + (X.cells 1).card +
            ∑ v, (X.triDeg v : ℝ) * max 1 (Real.logb 2 (X.triDeg v))) ∧
          ∀ w : ℕ, 2 ≤ w → (∀ v, X.nbrCount v ≤ w) →
            (𝒳.size : ℝ) ≤ K * (((X.cells 0).card : ℝ) + (X.cells 1).card +
              (X.cells 2).card * Real.logb 2 w) := by sorry

end SimplifiedQWR
