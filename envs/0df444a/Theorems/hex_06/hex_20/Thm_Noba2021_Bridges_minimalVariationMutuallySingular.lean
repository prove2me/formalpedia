-- Prove2me | Theorems.hex_06.hex_20.Thm_Noba2021_Bridges_minimalVariationMutuallySingular
-- name    : Noba2021.Bridges.minimalVariationMutuallySingular
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:37:37.279293+00:00
-- url     : https://prove2.me/theorems/062051a7-1b82-5d84-a8a7-7675fc6bb976
-- title:
--   Minimal variation gives mutually singular regulator measures
-- statement:
--   A common component would permit both monotone regulators to be reduced, contradicting their attainment of the path total variation.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_e6.hex_da.Thm_Noba2021_Bridges_commonStieltjesCorrection
import Theorems.hex_65.hex_27.Thm_Noba2021_Bridges_variationBoundFromMonotonePair
import Mathlib
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.minimalVariationMutuallySingular (Y : ℝ → ℝ) (A B : StieltjesFunction ℝ) (c : ℝ)
    (hY : ∀ t, Y t = A t - B t)
    (hc : A.measure (Iic c) = 0)
    (hmin : ∀ t ≥ c, eVariationOn Y (Icc c t) =
        ENNReal.ofReal (A t - A c + (B t - B c))) :
    A.measure ⟂ₘ B.measure := by sorry
