-- Prove2me | Theorems.hex_3c.hex_1f.Thm_HlawkaSchatten_SchattenSharpness_hlawka_of_dual_extrapolation
-- name    : HlawkaSchatten.SchattenSharpness.hlawka_of_dual_extrapolation
-- status  : Proved
-- author  : @DavidDenisov
-- created : 2026-12-17T23:36:20.433421+00:00
-- url     : https://prove2.me/theorems/3c1fbc91-1de0-5334-b102-31acf1f516de
-- title:
--   A two-point dual criterion for Hlawka bounds in real normed spaces
-- statement:
--   Let $E$ be a real normed space, $1<L\le K$, and $c=6(K-1)-2(L-1)$. Suppose every pair $F,G$ of norm-one functionals in the continuous dual satisfies
--   $$
--    \|LF-G\|+\|LG-F\|-2(L-1)\le c(2-\|F+G\|).
--   $$
--   Then every triple $A,B,C\in E$ satisfies
--   $$
--    \|A\|+\|B\|+\|C\|-\|A+B+C\|
--    \le K\sum_{\{X,Y\}}(\|X\|+\|Y\|-\|X+Y\|),
--   $$
--   where the sum counts the three pairs of positions even when inputs coincide.
--
--   In the matrix Hlawka problem this allows a dimension-independent bound via estimates on two-dimensional subspaces of the dual Schatten class. It does not assert the two-point hypothesis at the exact cyclic constant.
-- source:
--   Matrix Hlawka mission https://prove2.me/missions/49b70bc2-47db-4a02-9c0e-09cb693faab8 • Real symmetric reduction https://prove2.me/theorems/f23e26b6-a96a-4703-a78f-9238713ef33a. New formulation by Codex, drawing on Ezzeri Esa’s Schatten and cyclic definitions and the Prove2Me diagonal campaign.

import Mathlib.Analysis.Normed.Module.HahnBanach

theorem HlawkaSchatten.SchattenSharpness.hlawka_of_dual_extrapolation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K L : ℝ) (hL : 1 < L) (hK : L ≤ K)
    (binary : ∀ F G : E →L[ℝ] ℝ, ‖F‖ = 1 → ‖G‖ = 1 →
       ‖L • F - G‖ + ‖L • G - F‖ - 2*(L-1) ≤
        (6*(K-1)-2*(L-1))*(2-‖F+G‖)) (A B C : E) :
    ‖A‖+‖B‖+‖C‖-‖A+B+C‖ ≤
      K*((‖A‖+‖B‖-‖A+B‖)+(‖A‖+‖C‖-‖A+C‖)+(‖B‖+‖C‖-‖B+C‖)) := by sorry
