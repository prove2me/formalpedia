-- Prove2me | Theorems.hex_27.hex_ff.Thm_UnionShapley_proposition_6
-- name    : UnionShapley.proposition_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:45.064308+00:00
-- url     : https://prove2.me/theorems/27ffb004-c721-5213-8893-fa18a737727d
-- title:
--   Proposition 6 — two uniqueness characterizations of Union Shapley
-- statement:
--   Union Shapley is uniquely characterized both by Potential plus Singleton-Efficiency and by group Balanced Contributions plus Singleton-Efficiency.
--
--   Differences from the source:
--   - encoding: games (N, v) on arbitrary finite player sets N with v : 2^N → ℝ; values are functions of such games → players are natural numbers, N : Finset ℕ, and v : Finset ℕ → ℝ is read on subsets of N; PlayerValue/GroupValue bundle locality (they depend on v only through restrictGame N v); reason: one fixed infinite player universe in which every finite player set occurs, as the paper's Null Player Out and its infinite weight families presuppose; locality makes a Lean value exactly a function of the game (N, v)
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Proposition 6, p. 9 (PDF 9)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

/-- Kępczyński–Skibski, Proposition 6, both characterizations. -/
theorem proposition_6 :
    UniqueValue unionShapley (fun φ => IsPotential φ ∧ SingletonEfficiency φ) ∧
    UniqueValue unionShapley (fun φ => GroupBalancedContributions φ ∧ SingletonEfficiency φ) := by sorry

end UnionShapley
