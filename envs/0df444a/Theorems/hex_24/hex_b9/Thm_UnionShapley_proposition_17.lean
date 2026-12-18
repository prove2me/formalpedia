-- Prove2me | Theorems.hex_24.hex_b9.Thm_UnionShapley_proposition_17
-- name    : UnionShapley.proposition_17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:36.960785+00:00
-- url     : https://prove2.me/theorems/24b99606-5079-5f4a-8493-92891b673902
-- title:
--   Proposition 17 — seven-axiom characterization of Intersection Shapley
-- statement:
--   Intersection Shapley is the unique value satisfying Linearity, Symmetry, Dummifying Player, Weak Monotonicity, Null Player Out, Singleton-Efficiency, and Group Equality.
--
--   Differences from the source:
--   - encoding: games (N, v) on arbitrary finite player sets N with v : 2^N → ℝ; values are functions of such games → players are natural numbers, N : Finset ℕ, and v : Finset ℕ → ℝ is read on subsets of N; PlayerValue/GroupValue bundle locality (they depend on v only through restrictGame N v); reason: one fixed infinite player universe in which every finite player set occurs, as the paper's Null Player Out and its infinite weight families presuppose; locality makes a Lean value exactly a function of the game (N, v)
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Proposition 17, p. 16 (PDF 16)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

/-- Kępczyński–Skibski, Proposition 17. -/
theorem proposition_17 :
    UniqueValue intersectionShapley (fun φ =>
      GroupLinearity φ ∧ GroupSymmetry φ ∧ DummifyingPlayer φ ∧
      WeakMonotonicity φ ∧ GroupNullOut φ ∧ SingletonEfficiency φ ∧ GroupEquality φ) := by sorry

end UnionShapley
