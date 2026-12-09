-- Prove2me | Theorems.hex_1f.hex_22.Thm_Noba2021_Bridges_zeroPathExtendedVariation
-- name    : Noba2021.Bridges.zeroPathExtendedVariation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:33:54.0788+00:00
-- url     : https://prove2.me/theorems/1f22c247-e985-5802-95cb-f27cb09d2be3
-- title:
--   Variation including the initial reserve atom
-- statement:
--   The extended reserve variation from a negative starting time includes the absolute initial reserve and the subsequent path variation.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.zeroPathExtendedVariation (X : ℝ≥0 → ℝ) (x : ℝ) (h0 : X 0 = 0)
    (hBV : LocallyBoundedVariationOn X univ) (t : ℝ≥0) :
    let Y (s : ℝ) := if s < 0 then 0 else x + X s.toNNReal
    eVariationOn Y (Icc (-1 : ℝ) (t : ℝ)) =
      ENNReal.ofReal (variationOnFromTo X univ 0 t + |x|) := by sorry
