-- Prove2me | Theorems.hex_13.hex_ea.Thm_GirthFiltering_RandomFiltering_prepare_spec
-- name    : GirthFiltering.RandomFiltering.prepare_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:02:40.440008+00:00
-- url     : https://prove2.me/theorems/13eab11b-7eec-55ec-a5a2-ce836efd82ab
-- title:
--   Preprocessing: forest test, zero cycles, and zero-edge contraction
-- statement:
--   There is an absolute constant $C>0$ such that for every admissible input $G$ (undirected, nonnegative weights, no isolated vertices) with $n$ vertices and $m$ edges, the charged preprocessing routine `prepare` is cost-additive, costs at most $C(m+1)$, and:
--
--   1. it answers *forest* exactly when the girth is $g=+\infty$, and *zero cycle* exactly when $g=0$;
--   2. when it answers *positive* with $n'$ and a record list $E'$ (the positive edges with endpoints contracted along the zero-weight forest), then $0<n'\le n$, $E'\neq\emptyset$, $|E'|\le m$, all weights in $E'$ are positive, $n'$ is the number of vertices incident to $E'$, the original edge IDs in $E'$ are distinct and carry their original weights, and every cycle of $E'$ has weight at least $g$;
--   3. for every label vector $X$, the largest cycle bottleneck of $E'$ with labels $X$ read from the tape equals the critical threshold of $G$ in which zero-weight edges carry label $+\infty$,
--   $$\tau(E'_X)=T_G(\tilde X),\qquad \tilde X_e=\begin{cases}+\infty,&\ell(e)=0,\\ X_e,&\ell(e)>0,\end{cases}$$
--   and sampling the labels followed by Algorithm 2 returns this value at cost at most $C(m+1)$.
--
--   This justifies the paper's reduction to strictly positive weights.
-- source:
--   Yablon, Approximating the Girth of an Undirected, Weighted Graph for Larger Approximation Factors (STOC 2027 submission #59), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/59.pdf, Section 1.2 (pp. 2-3, zero-weight edges contracted, loops and parallel edges kept) and Algorithm 1 lines 3-5 (p. 3)

import Definitions.hex_22.hex_c6.Def_GirthFiltering_RandomFiltering_ListGraph
open scoped ENNReal

namespace GirthFiltering.RandomFiltering

theorem prepare_spec :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : WeightedGraph), Admissible G →
      CostAdditive (prepare G) ∧
      ((runCharged (prepare G)).1 = .forest ↔ girth G = ⊤) ∧
      ((runCharged (prepare G)).1 = .zeroCycle ↔ girth G = 0) ∧
      ((runCharged (prepare G)).2 : ℝ) ≤ C * (G.q + 1 : ℕ) ∧
      (∀ (nv : ℕ) (es : List ActiveEdge),
        (runCharged (prepare G)).1 = .positive nv es →
        0 < nv ∧ es ≠ [] ∧ nv ≤ G.n ∧ es.length ≤ G.q ∧
        (∀ e ∈ es, 0 < e.weight) ∧
        nv = (listVertices es).card ∧
        (es.map ActiveEdge.original).Nodup ∧
        (∀ e ∈ es, ∃ h : e.original < G.q, e.weight = G.weight ⟨e.original, h⟩) ∧
        (∀ C : ListCycle es, girth G ≤ ENNReal.ofReal (listWeight (cycleEdges C))) ∧
        (∀ X : Fin G.q → ℝ,
          listThreshold (es.map (fun e => { e with label := readTape G X e.original })) =
            criticalThreshold G (zeroExtendedLabels G X)) ∧
        (∀ X : Fin G.q → ℝ,
          CostAdditive (do findThreshold (← sampleEdges G es X)) ∧
          (runCharged (do findThreshold (← sampleEdges G es X))).1 =
            criticalThreshold G (zeroExtendedLabels G X) ∧
          ((runCharged (do findThreshold (← sampleEdges G es X))).2 : ℝ) ≤
            C * (G.q + 1 : ℕ))) := by sorry

end GirthFiltering.RandomFiltering
