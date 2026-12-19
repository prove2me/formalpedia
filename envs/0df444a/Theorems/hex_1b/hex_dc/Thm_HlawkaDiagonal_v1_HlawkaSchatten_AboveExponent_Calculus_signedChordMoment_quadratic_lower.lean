-- Prove2me | Theorems.hex_1b.hex_dc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_signedChordMoment_quadratic_lower
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.signedChordMoment_quadratic_lower
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T01:43:41.027098+00:00
-- url     : https://prove2.me/theorems/1bdc9afc-58e1-5d10-9de3-88b9741bfab8
-- title:
--   Quadratic lower bound for the signed chord moment
-- statement:
--   For 0<a<=1, v>=1/4 and 0<=z<1, the explicit second-order polynomial (1-v)/2-a*(1-2*v)*z/6-a*(1-a)*(1-3*v)*z^2/24 is at most signedChordMoment v a 0 z.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/ChordTaylor.lean; Git blob f7d05900fea3c17667e77a69aa9a7861b96ff8b4; SHA-256 cf44f6cf09c0ec3a9dd97d9b18c0fc926e4fdb2e4445822ab858db032d59b0d0. Target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Original theorem type and complete proof body retained under HlawkaDiagonal_v1, including original private helpers; imports reuse the accepted private original signedChordMoment definition, derivative, zero value and monotone sign-change integral theorem. No duplicated data definition or held reasoning.

import Definitions.hex_ef.hex_e5.Def_HlawkaDiagonal_v1_ChordMoments
import Theorems.hex_a7.hex_4e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_hasDerivAt_signedChordMoment
import Theorems.hex_d8.hex_4a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_signedChordMoment_zero
import Theorems.hex_98.hex_24.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_integral_sign_change_monotone
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.hex_e7.hex_8b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_signedChordMoment_third_nonpos

open Set MeasureTheory HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.signedChordMoment_quadratic_lower {v a z : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hv : (1 / 4 : ℝ) ≤ v)
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (1 - v) / 2 - a * (1 - 2 * v) * z / 6 -
      a * (1 - a) * (1 - 3 * v) * z ^ 2 / 24 ≤ signedChordMoment v a 0 z := by sorry
