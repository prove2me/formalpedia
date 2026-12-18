-- Prove2me | Theorems.hex_3c.hex_32.Thm_UnionShapley_corollary_1
-- name    : UnionShapley.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:57.363496+00:00
-- url     : https://prove2.me/theorems/3c32a66e-b1e4-5087-964e-879eda57f605
-- title:
--   Corollary 1 — axiomatic characterization of Merge Shapley
-- statement:
--   Merge Shapley is the unique group value extending Shapley and satisfying Linearity, Symmetry, Dummy Player, Null Player Out, and Marichal's Dummy Coalition axiom.
--
--   Differences from the source:
--   - encoding: games (N, v) on arbitrary finite player sets N with v : 2^N → ℝ; values are functions of such games → players are natural numbers, N : Finset ℕ, and v : Finset ℕ → ℝ is read on subsets of N; PlayerValue/GroupValue bundle locality (they depend on v only through restrictGame N v); reason: one fixed infinite player universe in which every finite player set occurs, as the paper's Null Player Out and its infinite weight families presuppose; locality makes a Lean value exactly a function of the game (N, v)
--   - encoding: the merged player [S] of the game (N \ S ∪ {[S]}, v_[S]) → [S] is the fresh player mergedPlayer N = N.sup id + 1 ∉ N; mergeCarrier N S = insert [S] (N \ S); mergedGame N S v reads v(T \ {[S]} ∪ S) when [S] ∈ T; reason: the paper introduces [S] as a new player symbol; a fresh natural number realizes it inside the single player universe
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Corollary 1, p. 13 (PDF 13)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

/-- Kępczyński–Skibski, Corollary 1. -/
theorem corollary_1 :
    UniqueValue mergeShapley (fun φ =>
      ExtendsPlayerValue φ shapleyValue ∧ GroupLinearity φ ∧ GroupSymmetry φ ∧
      GroupDummyPlayer φ ∧ GroupNullOut φ ∧ DummyCoalitionAxiom φ) := by sorry

end UnionShapley
