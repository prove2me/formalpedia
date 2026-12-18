-- Prove2me | Theorems.hex_2f.hex_2e.Thm_UnionShapley_proposition_19
-- name    : UnionShapley.proposition_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:38.067416+00:00
-- url     : https://prove2.me/theorems/2f2e2795-cc16-5c1b-a8f5-2245a2fdbbfe
-- title:
--   Proposition 19 — pair decomposition determines Union and Intersection Shapley
-- statement:
--   If corresponding group and synergy semivalues both extend Shapley and their values on every two-player coalition sum to the two individual Shapley values, then the group value equals Union Shapley and the synergy value equals Intersection Shapley on every such coalition.
--
--   Differences from the source:
--   - encoding: games (N, v) on arbitrary finite player sets N with v : 2^N → ℝ; values are functions of such games → players are natural numbers, N : Finset ℕ, and v : Finset ℕ → ℝ is read on subsets of N; PlayerValue/GroupValue bundle locality (they depend on v only through restrictGame N v); reason: one fixed infinite player universe in which every finite player set occurs, as the paper's Null Player Out and its infinite weight families presuppose; locality makes a Lean value exactly a function of the game (N, v)
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Proposition 19, p. 16 (PDF 16)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

/-- Kępczyński–Skibski, Proposition 19, with both conclusion equalities. -/
theorem proposition_19 (φ φhat : GroupValue)
    (hcorr : Corresponding φ φhat)
    (hφ : ExtendsPlayerValue φ shapleyValue)
    (hφhat : ExtendsPlayerValue φhat shapleyValue)
    (hdecomp : ∀ (N : Finset ℕ) (v : Game) (i j : ℕ), i ∈ N → j ∈ N →
      φ N v {i, j} + φhat N v {i, j} = shapleyValue N v i + shapleyValue N v j) :
    (∀ (N : Finset ℕ) (v : Game) (i j : ℕ), i ∈ N → j ∈ N →
      φ N v {i, j} = unionShapley N v {i, j}) ∧
    (∀ (N : Finset ℕ) (v : Game) (i j : ℕ), i ∈ N → j ∈ N →
      φhat N v {i, j} = intersectionShapley N v {i, j}) := by sorry

end UnionShapley
