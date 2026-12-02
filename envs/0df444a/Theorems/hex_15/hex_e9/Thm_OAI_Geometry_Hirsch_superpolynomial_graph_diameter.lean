-- Prove2me | Theorems.hex_15.hex_e9.Thm_OAI_Geometry_Hirsch_superpolynomial_graph_diameter
-- name    : OAI.Geometry.Hirsch.superpolynomial_graph_diameter
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T19:48:35.691428+00:00
-- url     : https://prove2.me/theorems/15e977df-def8-5ca8-a0d4-4689afebe770
-- title:
--   Theorem 1.1, s(n) = 1 — superpolynomial edge diameter with exactly n facets and subpolynomial dimension
-- statement:
--   OpenAI, p. 1: “For every sufficiently large $n$, we construct a bounded simple rational polytope with exactly $n$ facets whose graph diameter grows faster than every fixed power of $n$. Its dimension grows more slowly than every positive power of $n$.”
--
--   The statement: there is a sequence of rational polytopes $P_n$ such that for all sufficiently large $n$, $P_n$ is simple, its edge graph is connected and it has exactly $n$ facets; the dimensions of the $P_n$ form a `Subpolynomial` sequence; and the diameters of their edge graphs form a `Superpolynomial` sequence.
--
--   *Formalization note.* The diameter is Mathlib's `SimpleGraph.diam` of the edge graph, which is $0$ for a disconnected graph; the statement asserts connectedness for large $n$.
-- source:
--   OpenAI, Superpolynomial graph diameter of simple polytopes, OpenAI Math Release preprint, November 24, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026/paper.pdf, p. 1, Abstract; Theorem 1.1 with s(n) = 1; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Hirsch.lean (result family 380), Apache License 2.0

import Definitions.hex_75.hex_ed.Def_OAIHirschPolytopes

open Set Filter Module

namespace OAI.Geometry.Hirsch

theorem superpolynomial_graph_diameter :
    ∃ family : ℕ → Polytope,
      (∀ᶠ n in atTop, Simple (family n).body ∧ (graph (family n).body 1).Connected ∧
        (family n).facetCount = n) ∧
      Subpolynomial (fun n => (family n).dimension) ∧
      Superpolynomial (fun n => (graph (family n).body 1).diam) := by
  sorry

end OAI.Geometry.Hirsch
