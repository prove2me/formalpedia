-- Prove2me | Theorems.hex_01.hex_81.Thm_SimplifiedQWR_lemma_3_2
-- name    : SimplifiedQWR.lemma_3_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:44.713001+00:00
-- url     : https://prove2.me/theorems/0181e01e-1c9e-59d2-812d-4301d69099a1
-- title:
--   Lemma 3.2: bounded-degree cell-complex cone over a degree-3 graph (corrected: size $O(|V|+N\max(1,\log N))$)
-- statement:
--   There is an absolute constant $K$ such that the following holds. Let $X$ be a nonempty finite graph with $N$ edges in which every vertex has degree at most $3$. Then there is a polygonal cell complex $Y$ containing $X$ as a subcomplex such that $(Y,X)$ is homotopy equivalent to $(\operatorname{cone}X,X)$, i.e. $Y$ is contractible, with
--
--   $$|Y|\le K\bigl(|V(X)|+N\max(1,\log_2N)\bigr),$$
--
--   and
--
--   1. every vertex of $Y$ is incident to at most $5$ edges, every edge to at most $4$ faces, every face has at most $5$ edges;
--   2. every vertex of $X$ is incident to at most $4$ edges of $Y$, at most one of which is not an edge of $X$;
--   3. every edge of $X$ is incident to at most $1$ face.
--
--   This bounded-degree cone is the building block of the check cones of the weight-reduced code.
--
--   Differences from the source:
--   - correction: |Y| = O(N log N) → |Y| ≤ K(|V(X)| + N·max(1, log₂ N)); reason: the printed bound fails for graphs with isolated vertices (a cone needs at least |V(X)| cells while N log N may be 0) and at N = 1 (log 1 = 0); for graphs without isolated vertices and N ≥ 2 both bounds agree up to the constant
--   - encoding: X any graph (cone(∅) = ∅ by the definition on p. 11) → X nonempty; reason: a contractible space is nonempty; for X = ∅ the empty complex is the cone
--   - reading: "(Y, X) is homotopy equivalent to (cone(X), X)" → X embedded as a subcomplex of Y and Y contractible; reason: equivalent for CW pairs: cone(X) is contractible and a subcomplex inclusion is a cofibration
--   - reading: "graph", "cell complex" → finite simple graph; polygonal 2-complex with simple 1-skeleton and faces on simple cycles; reason: the lemma is applied to simple sparsified boundaries; the statement asks for a complex, which may be taken regular
--   - encoding: "≤ 3 edges within X" → implied by the hypothesis that X has maximum degree 3; reason: same content
-- source:
--   Hsieh, Li, Lin, Simplified Quantum Weight Reduction with Optimal Bounds, arXiv:2510.09601v2, Lemma 3.2, p. 15; cone condition p. 14

import Mathlib
import Definitions.hex_a3.hex_67.Def_SimplifiedQWR_Complexes

open Matrix
open scoped Classical

namespace SimplifiedQWR

/-- Lemma 3.2 (arXiv:2510.09601v2, p. 15). There is an absolute constant `K` such that for every
nonempty finite graph `X` of maximum degree at most `3` with `N` edges there is a polygonal cell
complex `Y` containing `X` as a subcomplex with `(Y, X) ≃ (cone X, X)` (`Y` contractible), with
`|Y| ⩽ K (|V(X)| + N max(1, log₂ N))`, every vertex on at most `5` edges, every edge on at most `4`
faces, every face with at most `5` edges, and, for the cells of `X`, every vertex on at most `4`
edges of which at most one is not an edge of `X`, every edge of `X` on at most one face. -/
theorem lemma_3_2 :
    ∃ K : ℝ, 0 < K ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
        [DecidableRel G.Adj], MaxDegLE G 3 →
        ∃ (Y : PolyComplex) (j : V → Y.V), Y.IsConeOver G j ∧
          (Y.size : ℝ) ≤ K * ((Fintype.card V : ℝ) +
            (G.edgeFinset.card : ℝ) * max 1 (Real.logb 2 G.edgeFinset.card)) ∧
          (∀ v, Y.vertexDeg v ≤ 5) ∧ (∀ e ∈ Y.E, Y.edgeFaceDeg e ≤ 4) ∧
          (∀ f, Y.faceSize f ≤ 5) ∧
          (∀ v : V, Y.vertexDeg (j v) ≤ 4 ∧
            (Y.E.filter (fun e => j v ∈ e ∧ ∀ u u', G.Adj u u' → e ≠ s(j u, j u'))).card ≤ 1) ∧
          (∀ u v, G.Adj u v → Y.edgeFaceDeg s(j u, j v) ≤ 1) := by sorry

end SimplifiedQWR
