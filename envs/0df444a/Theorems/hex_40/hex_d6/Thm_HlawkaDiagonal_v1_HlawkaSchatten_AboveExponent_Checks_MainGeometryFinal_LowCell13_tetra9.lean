-- Prove2me | Theorems.hex_40.hex_d6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell13_tetra9
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13.tetra9
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-14T23:42:20.353335+00:00
-- url     : https://prove2.me/theorems/40d633d6-0ca2-53c1-8095-53a44da894e7
-- title:
--   MAIN low-cell 13 tetrahedral certificate tetra9
-- statement:
--   Under the four exact affine nonnegativity hypotheses in the original source tetra9, construct eight nonnegative weights summing to one whose vertex-weighted coordinates are a,b,m. All coefficients and hypotheses are retained verbatim.
-- source:
--   Ezzeri Esa, Hlawka diagonal, source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainGeometryFinal/LowCell13Final.lean; Git blob ab93232ebf134b725f67cdb8d132dfabf511ce62; SHA-256 a4a152a025c76c02ba6c159a106f8c040d860e3653872829b6fefd16446f7b63. Port target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Only module/public-import syntax and namespace adapted. Original closed-cell bounds, vertices and coverage claim retained; twelve original private proof helpers remain local. Selected original private lemma HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13.tetra9; mathematical type and proof body unchanged.

import Definitions.hex_81.hex_41.Def_HlawkaDiagonal_v1_MainGeometryFinal_LowCell13_Vertices
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13.tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ))
    (hq1 : 0 ≤ (-30325 / 5122 : ℝ) * a + (-10625 / 5122 : ℝ) * b + (-10625 / 5122 : ℝ) * m + (18505 / 5122 : ℝ))
    (hq2 : 0 ≤ (17225 / 8274 : ℝ) * a + (-41875 / 8274 : ℝ) * b + (17225 / 8274 : ℝ) * m + (-8951 / 8274 : ℝ))
    (hq3 : 0 ≤ (-82850 / 17927 : ℝ) * a + (-23750 / 17927 : ℝ) * b + (-151800 / 17927 : ℝ) * m + (124220 / 17927 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by sorry
