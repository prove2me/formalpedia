-- Prove2me | Theorems.hex_14.hex_20.Thm_UnionShapley_theorem_3
-- name    : UnionShapley.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:40.670254+00:00
-- url     : https://prove2.me/theorems/1420dcd2-163c-5a1c-bf90-81ca83e9f647
-- title:
--   Theorem 3 — sequential extensions iff Potential
-- statement:
--   A group value is a sequential extension of some player value if and only if it has a normalized potential representation $\phi_S(N,v)=f(N,v)-f(N\setminus S,v)$.
--
--   Differences from the source:
--   - encoding: games (N, v) on arbitrary finite player sets N with v : 2^N → ℝ; values are functions of such games → players are natural numbers, N : Finset ℕ, and v : Finset ℕ → ℝ is read on subsets of N; PlayerValue/GroupValue bundle locality (they depend on v only through restrictGame N v); reason: one fixed infinite player universe in which every finite player set occurs, as the paper's Null Player Out and its infinite weight families presuppose; locality makes a Lean value exactly a function of the game (N, v)
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Theorem 3, p. 9 (PDF 9)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

/-- Kępczyński–Skibski, Theorem 3. -/
theorem theorem_3 (φ : GroupValue) :
    (∃ ψ : PlayerValue, IsSequentialExtension φ ψ) ↔ IsPotential φ := by sorry

end UnionShapley
