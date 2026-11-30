-- Prove2me | Theorems.hex_46.hex_3d.Thm_ExactDynamicSSSP_ExpectedUpdate_init_cost
-- name    : ExactDynamicSSSP.ExpectedUpdate.init_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:05:33.251006+00:00
-- url     : https://prove2.me/theorems/463dcc48-0974-5b21-9ae6-e1a26b8ce35b
-- title:
--   Initialization takes $O(m+n\log n)$ work
-- statement:
--   Initialization runs Dijkstra's algorithm from the source $s$ with the global Fibonacci heap and then builds all incoming arc records. Let $W(G,s)$ denote its actual work (every primitive step, including the actual work of every heap operation) on a weighted digraph $G$ with $n$ vertices and $m$ arcs.
--
--   **Claim.** There are constants $K>0$ and $n_0$ such that for all $n\ge n_0$, all such $G$ and all $s$,
--
--   $$W(G,s)\le K\,(m+n\log n).$$
--
--   This is the initialization bound of Theorem 6.1; it rests on the standard Fibonacci-heap potential argument, with the heap empty at the start and at the end.
-- source:
--   Liang–Chen–Zhang, STOC 2027 submission #223, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/223.pdf, §3.2 p. 3 and Theorem 6.1 p. 8 ("Initialization takes $O(m+n\log n)$ time"); Fredman–Tarjan, J. ACM 34(3), 1987

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate

/-- Initialization (Dijkstra with the Fibonacci heap, then the incoming records) takes actual
work `O(m + n log n)`. -/
theorem init_cost :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (G : WDigraph n) (s : Fin n),
      ((initDS G s).cost : ℝ) ≤ K * (G.numArcs + n * Real.log n) := by sorry

end ExactDynamicSSSP.ExpectedUpdate
