-- Prove2me | Theorems.hex_22.hex_7f.Thm_UnionShapley_theorem_10
-- name    : UnionShapley.theorem_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:41.742605+00:00
-- url     : https://prove2.me/theorems/227fbd90-e802-5c64-9b6f-4da90a7a5553
-- title:
--   Theorem 10 — characterization of group weak consistent semivalues
-- statement:
--   A group value satisfies Linearity, Symmetry, Dummy Player, Weak Monotonicity on positive games, and Null Player Out if and only if it has one infinite nonnegative dividend-weight family $p_t^q$, with $p_1^1=1$.
--
--   Differences from the source:
--   - encoding: games (N, v) on arbitrary finite player sets N with v : 2^N → ℝ; values are functions of such games → players are natural numbers, N : Finset ℕ, and v : Finset ℕ → ℝ is read on subsets of N; PlayerValue/GroupValue bundle locality (they depend on v only through restrictGame N v); reason: one fixed infinite player universe in which every finite player set occurs, as the paper's Null Player Out and its infinite weight families presuppose; locality makes a Lean value exactly a function of the game (N, v)
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Theorem 10, p. 11 (PDF 11)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

/-- Kępczyński–Skibski, Theorem 10. -/
theorem theorem_10 (φ : GroupValue) :
    (GroupLinearity φ ∧ GroupSymmetry φ ∧ GroupDummyPlayer φ ∧
      WeakMonotonicity φ ∧ GroupNullOut φ) ↔
      IsGroupWeakConsistentSemivalue φ := by sorry

end UnionShapley
