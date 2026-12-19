-- Prove2me | Theorems.hex_3e.hex_bb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_product_lower
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.two_knot_product_lower
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T02:23:44.859974+00:00
-- url     : https://prove2.me/theorems/3ebbd181-7a8e-5b98-82b7-c3dd3b7fa23e
-- title:
--   two knot product lower
-- statement:
--   Original exact two-knot algebra lemma two_knot_product_lower, with every source hypothesis and both original knot values retained. See the formal statement for its exact identity or inequality.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/TwoKnotAngularInterpolation.lean; Git blob 81e230bd535dca248a7fc298dfe6cbed346d3049; SHA-256 2bf28e4ac164f7d44684bc10f233af508340ee48fed076025950dde7f1667fd3. Target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Original mathematical type and proof body retained; only root-name/import packaging. Public Mathlib definitions reused; no new definitions or held project dependencies.

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_87.hex_1d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_covariance

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.two_knot_product_lower {a b x0 x1 y0 y1 : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (horder : 0 ≤ (x0-x1)*(y0-y1)) :
    (a*x0+b*x1)*(a*y0+b*y1) ≤ a*x0*y0+b*x1*y1 := by sorry
