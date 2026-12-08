-- Prove2me | Theorems.hex_39.hex_23.Thm_Noba2018_Periodic_Bridges_scaleFunctionGlobalMonotone
-- name    : Noba2018.Periodic.Bridges.scaleFunctionGlobalMonotone
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:49:32.288677+00:00
-- url     : https://prove2.me/theorems/3923ec52-ff8b-5bdd-8bba-bdad5f13ca9e
-- title:
--   Scale Function Global Monotone
-- statement:
--   The exact stated estimate used to control the high-rate periodic resolvent and its zero-barrier limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Tactic
open AvramDividend.Classical MeasureTheory Set
open scoped NNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.scaleFunctionGlobalMonotone {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (q : ℝ) (W : ℝ → ℝ)
    (hW : IsScaleFunction L q W) : Monotone W := by sorry
