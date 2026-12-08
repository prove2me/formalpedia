-- Prove2me | Theorems.hex_1f.hex_09.Thm_AHU_PathProblems_theorem_5_1
-- name    : AHU.PathProblems.theorem_5_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:54:08.288566+00:00
-- url     : https://prove2.me/theorems/1f094ae1-2fef-5d5b-8525-b668d37ff5f7
-- title:
--   Theorem 5.1 — Kruskal's algorithm finds a minimum-cost spanning tree, in $O(d\log e)$ loop time and $O(e\log e)$ total time
-- statement:
--   There is a constant $C$ such that for every connected undirected graph $G=(V,E)$ on a finite vertex set and every real cost function $c$ on its edges, with $e=\|E\|$:
--   * the loop of lines 5–10 of Algorithm 5.1 can be run from the initial state until $\|VS\|\le1$ (line 6 never finds $Q$ empty);
--   * every such run satisfies the following, whichever lowest-cost edge line 6 chooses and however line 9 breaks ties between equal sets. Let $d$ be the number of edges it examines. Then:
--     - the final $T$ is the edge set of a minimum-cost spanning tree for $G$;
--     - if $e\ge2$, the time spent in the loop is at most $C\,d\log_2e$;
--     - if $e\ge2$, the total time (lines 1–4 and the loop) is at most $C\,e\log_2e$.
--
--   Time is measured in the cost model of the Algorithm 5.1 definition: heap of §3.4 for $Q$, name array with relabelling of the smaller set for $VS$.
--
--   Differences from the source:
--   - reading: the time of Algorithm 5.1 with Q a priority queue and VS a disjoint-set structure (proof, p. 176: O(log e) per lowest-cost edge, fast disjoint-set union) → explicit cost model: heap construction ‖E‖, ⌊log₂ m⌋ + 1 per delete-min from a heap of m edges, VS as a name array relabelling the smaller set (|smaller| per union), 1 per line 8 and line 10, ‖V‖ for line 4; reason: the book does not fix the implementation; the heap costs are those of §3.4, and the relabel-smaller union gives the same O(d log e) bound as the fast disjoint-set union the proof mentions
--   - reading: if d edges are examined in the loop of lines 5–10, then the time spent is O(d log e) → the time of the loop of lines 5–10 is ≤ C · d · ⌊log₂ e⌋; the total time including lines 1–4 is ≤ C · e · ⌊log₂ e⌋; reason: initialization costs Θ(e), which is not O(d log e) when d ≪ e, so 'the time spent' is the loop's; the total is the theorem's 'hence O(e log e)'
--   - reading: O(d log e), O(e log e) (log to base 2) → bounds required for e ≥ 2, with ⌊log₂ e⌋ (Nat.log 2); reason: at e ≤ 1 the bound C·d·log e is 0 and cannot hold; for e ≥ 2 the floor is within a factor 2 of log₂ e
--   - encoding: choose (v, w), an edge in Q of lowest cost; Algorithm 5.1 finds a minimum-cost spanning tree → relational run KLoop allowing every lowest-cost choice and both tie-breaks in line 9; existence of a terminating run plus correctness of every terminating run; ∃ C uniform over all graphs; reason: the book leaves the choice open; 'finds' means the algorithm terminates with a minimum-cost spanning tree
--   - encoding: undirected graph G = (V, E) with real costs on edges → SimpleGraph V on a Fintype V, c : Sym2 V → ℝ; output T as SimpleGraph.fromEdgeSet T; reason: AHU's graphs are finite, without self-loops or parallel edges
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 5.1, p. 176

import Mathlib
import Definitions.hex_38.hex_62.Def_AHU_PathProblems_SpanningTree
import Definitions.hex_34.hex_20.Def_AHU_PathProblems_Algorithm51

namespace AHU.PathProblems

/-- **Theorem 5.1 (AHU 1974, p. 176).** Algorithm 5.1 finds a minimum-cost spanning tree if the
graph `G` is connected. If `d` edges are examined in the loop of lines 5–10, then the time spent
is `O(d log e)`, where `e = ‖E‖`. Hence Algorithm 5.1 requires at most `O(e log e)` time.

There is one constant `C` such that for every connected undirected graph `G` on a finite vertex
set with real edge costs `c`:
* the loop of lines 5–10 can be run to termination from the initial state (line 6 never gets
  stuck), and
* every such run, whatever lowest-cost edge line 6 chooses and however ties in line 9 are
  broken, examines some number `d` of edges, and
  - the final `T` is the edge set of a minimum-cost spanning tree for `G`;
  - if `e ≥ 2`, the time spent in the loop is at most `C · d · log₂ e`;
  - if `e ≥ 2`, the total time (lines 1–4 and the loop) is at most `C · e · log₂ e`. -/
theorem theorem_5_1 : ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : Sym2 V → ℝ), G.Connected →
      (∃ d t s, KLoop c (kInit G) d t s) ∧
      ∀ d t s, KLoop c (kInit G) d t s →
        IsMinCostSpanningTree G c (SimpleGraph.fromEdgeSet (s.T : Set (Sym2 V))) ∧
        (2 ≤ G.edgeFinset.card → t ≤ C * d * Nat.log 2 G.edgeFinset.card) ∧
        (2 ≤ G.edgeFinset.card →
          kInitCost G + t ≤ C * G.edgeFinset.card * Nat.log 2 G.edgeFinset.card) := by sorry

end AHU.PathProblems
