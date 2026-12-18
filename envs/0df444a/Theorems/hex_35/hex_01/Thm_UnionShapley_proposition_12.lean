-- Prove2me | Theorems.hex_35.hex_01.Thm_UnionShapley_proposition_12
-- name    : UnionShapley.proposition_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:43.259667+00:00
-- url     : https://prove2.me/theorems/3501f061-69e1-5bb7-a39a-77d71c8bb383
-- title:
--   Proposition 12 — generalized group semivalues in the group class are merge extensions
-- statement:
--   Every group weak consistent semivalue that also has the full Marichal generalized-semivalue marginal-contribution representation is a merge extension.
--
--   Differences from the source:
--   - encoding: games (N, v) on arbitrary finite player sets N with v : 2^N → ℝ; values are functions of such games → players are natural numbers, N : Finset ℕ, and v : Finset ℕ → ℝ is read on subsets of N; PlayerValue/GroupValue bundle locality (they depend on v only through restrictGame N v); reason: one fixed infinite player universe in which every finite player set occurs, as the paper's Null Player Out and its infinite weight families presuppose; locality makes a Lean value exactly a function of the game (N, v)
--   - encoding: the merged player [S] of the game (N \ S ∪ {[S]}, v_[S]) → [S] is the fresh player mergedPlayer N = N.sup id + 1 ∉ N; mergeCarrier N S = insert [S] (N \ S); mergedGame N S v reads v(T \ {[S]} ∪ S) when [S] ∈ T; reason: the paper introduces [S] as a new player symbol; a fresh natural number realizes it inside the single player universe
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Proposition 12, p. 13 (PDF 13)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

/-- Kępczyński–Skibski, Proposition 12. -/
theorem proposition_12 (φ : GroupValue)
    (hg : IsGroupWeakConsistentSemivalue φ) (hm : IsGeneralizedSemivalue φ) :
    ∃ ψ : PlayerValue, IsMergeExtension φ ψ := by sorry

end UnionShapley
