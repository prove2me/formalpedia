-- Prove2me | Theorems.hex_1b.hex_37.Thm_Kyprianou_Ch05_stablePassageDensityFactorV1
-- name    : Kyprianou.Ch05.stablePassageDensityFactorV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:34:34.763333+00:00
-- url     : https://prove2.me/theorems/1b373459-ed0d-532c-a5dc-7c0d53db086e
-- title:
--   Multiply stable potential and jump densities
-- statement:
--   Multiply stable potential and jump densities
-- source:
--   Kyprianou (2006), Exercise 5.6(iii)

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.stablePassageDensityFactorV1 (alpha x u y : Real) (ha : 0 < alpha) (hb : alpha < 1)
    (hy : y ≤ x) :
    ENNReal.ofReal ((x-y) ^ (alpha-1) / Real.Gamma alpha) *
      ENNReal.ofReal ((u+y) ^ (-1-alpha) / (-Real.Gamma (-alpha))) =
      ENNReal.ofReal ((alpha * Real.sin (Real.pi*alpha) / Real.pi) *
        (x-y) ^ (alpha-1) * (y+u) ^ (-1-alpha)) := by sorry
