-- Prove2me | Theorems.hex_3d.hex_65.Thm_UnionShapley_theorem_16
-- name    : UnionShapley.theorem_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:42.505808+00:00
-- url     : https://prove2.me/theorems/3d6531e5-7c1a-5c2e-b0de-86e702bb7d70
-- title:
--   Theorem 16 — characterization of synergy semivalues
-- statement:
--   A group value satisfies Linearity, Symmetry, Dummifying Player, Weak Monotonicity, and Null Player Out if and only if it is a synergy semivalue.
--
--   Differences from the source:
--   - encoding: games (N, v) on arbitrary finite player sets N with v : 2^N → ℝ; values are functions of such games → players are natural numbers, N : Finset ℕ, and v : Finset ℕ → ℝ is read on subsets of N; PlayerValue/GroupValue bundle locality (they depend on v only through restrictGame N v); reason: one fixed infinite player universe in which every finite player set occurs, as the paper's Null Player Out and its infinite weight families presuppose; locality makes a Lean value exactly a function of the game (N, v)
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Theorem 16, p. 14 (PDF 14)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

/-- Kępczyński–Skibski, Theorem 16. -/
theorem theorem_16 (φ : GroupValue) :
    (GroupLinearity φ ∧ GroupSymmetry φ ∧ DummifyingPlayer φ ∧
      WeakMonotonicity φ ∧ GroupNullOut φ) ↔ IsSynergySemivalue φ := by sorry

end UnionShapley
