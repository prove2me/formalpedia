-- Prove2me | Theorems.hex_27.hex_69.Thm_OAI_Geometry_Hirsch_graph_diameter_beats_polynomials
-- name    : OAI.Geometry.Hirsch.graph_diameter_beats_polynomials
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T19:48:46.207251+00:00
-- url     : https://prove2.me/theorems/27697455-ecad-524d-abc1-320e807784fa
-- title:
--   Theorem 1.1, s(n) = 1 — the edge diameter eventually exceeds every polynomial in the facet count
-- statement:
--   OpenAI, p. 1: “We construct bounded polytopes whose diameter grows faster than every fixed power of their facet count.”
--
--   The statement: there is one sequence of rational polytopes $P_n$ such that for all sufficiently large $n$, $P_n$ is simple, its edge graph is connected and it has exactly $n$ facets; the dimensions form a `Subpolynomial` sequence; and for every real polynomial $p$, for all sufficiently large $n$, $p(n)$ is strictly less than the diameter of the edge graph of $P_n$.
--
--   *Formalization note.* The sequence is chosen before the polynomial; only the threshold in $n$ depends on $p$. The paper's sentence compares the diameter with powers of the facet count; the statement compares it with $p(n)$ for the index $n$, which by the first clause is the facet count of $P_n$ for all sufficiently large $n$. The diameter is Mathlib's `SimpleGraph.diam` of the edge graph, which is $0$ for a disconnected graph.
-- source:
--   OpenAI, Superpolynomial graph diameter of simple polytopes, OpenAI Math Release preprint, November 24, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026/paper.pdf, p. 1, §1, first paragraph; Theorem 1.1 with s(n) = 1; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Hirsch.lean (result family 380), Apache License 2.0

import Definitions.hex_75.hex_ed.Def_OAIHirschPolytopes

open Set Filter Module

namespace OAI.Geometry.Hirsch

theorem graph_diameter_beats_polynomials :
    ∃ family : ℕ → Polytope,
      (∀ᶠ n in atTop, Simple (family n).body ∧ (graph (family n).body 1).Connected ∧
        (family n).facetCount = n) ∧
      Subpolynomial (fun n => (family n).dimension) ∧
      ∀ p : Polynomial ℝ, ∀ᶠ n : ℕ in atTop, p.eval (n : ℝ) < (graph (family n).body 1).diam := by
  sorry

end OAI.Geometry.Hirsch
