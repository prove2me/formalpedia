-- Prove2me | Theorems.hex_10.hex_d9.Thm_truncatedNegativeLargeJumpMomentV2
-- name    : truncatedNegativeLargeJumpMomentV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:47:24.50504+00:00
-- url     : https://prove2.me/theorems/10d959d3-d63c-5242-8483-246607a1389c
-- title:
--   Large-jump negative truncated moment equals the unit-cutoff tail integral plus its initial mass
-- statement:
--   For u>1, the negative part of the large-jump Lévy measure, truncated at u and integrated, equals its total negative mass plus the ordinary negative tail integral between 1 and u.
-- source:
--   Kyprianou (2006), Theorem 7.2; Sato (2001), Theorem 5.8; layer-cake formula

import Definitions.hex_b9.hex_82.Def_Kyprianou_Ch07_EricksonIIDCriteria
import Definitions.hex_0e.hex_b8.Def_Kyprianou_Ch07_LevyTailTestsV2
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch07
open scoped ENNReal NNReal
set_option autoImplicit false

theorem truncatedNegativeLargeJumpMomentV2
    (Pi : Measure Real) (u : Real) (hu : 1 < u) :
    let F := Pi.restrict {z : Real | 1 ≤ |z|}
    iidNegativeTruncatedMean F u = F (Iio 0) + negativeIntegratedTailV2 Pi u := by
  sorry
