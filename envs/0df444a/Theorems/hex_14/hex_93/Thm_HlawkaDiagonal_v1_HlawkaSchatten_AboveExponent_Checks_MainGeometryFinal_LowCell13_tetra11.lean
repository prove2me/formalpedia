-- Prove2me | Theorems.hex_14.hex_93.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell13_tetra11
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13.tetra11
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-14T23:43:36.773045+00:00
-- url     : https://prove2.me/theorems/1493756e-eec4-57c7-b192-1586fbd146d2
-- title:
--   MAIN low-cell 13 tetrahedral certificate tetra11
-- statement:
--   Under the four exact affine nonnegativity hypotheses in the original source tetra11, construct eight nonnegative weights summing to one whose vertex-weighted coordinates are a,b,m. All coefficients and hypotheses are retained verbatim.
-- source:
--   Ezzeri Esa, Hlawka diagonal, source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainGeometryFinal/LowCell13Final.lean; Git blob ab93232ebf134b725f67cdb8d132dfabf511ce62; SHA-256 a4a152a025c76c02ba6c159a106f8c040d860e3653872829b6fefd16446f7b63. Port target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Only module/public-import syntax and namespace adapted. Original closed-cell bounds, vertices and coverage claim retained; twelve original private proof helpers remain local. Selected original private lemma HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13.tetra11; mathematical type and proof body unchanged.

import Definitions.hex_81.hex_41.Def_HlawkaDiagonal_v1_MainGeometryFinal_LowCell13_Vertices
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13.tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (-15200 / 7833 : ℝ) * a + (40000 / 7833 : ℝ) * b + (-15200 / 7833 : ℝ) * m + (15200 / 7833 : ℝ))
    (hq1 : 0 ≤ (58150 / 7833 : ℝ) * a + (6250 / 2611 : ℝ) * b + (58150 / 7833 : ℝ) * m + (-58150 / 7833 : ℝ))
    (hq2 : 0 ≤ (-57200 / 7833 : ℝ) * a + (-21250 / 7833 : ℝ) * b + (8075 / 7833 : ℝ) * m + (18035 / 7833 : ℝ))
    (hq3 : 0 ≤ (4750 / 2611 : ℝ) * a + (-12500 / 2611 : ℝ) * b + (-51025 / 7833 : ℝ) * m + (10916 / 2611 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by sorry
