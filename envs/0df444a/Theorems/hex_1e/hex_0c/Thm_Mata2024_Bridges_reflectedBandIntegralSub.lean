-- Prove2me | Theorems.hex_1e.hex_0c.Thm_Mata2024_Bridges_reflectedBandIntegralSub
-- name    : Mata2024.Bridges.reflectedBandIntegralSub
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:19:10.840869+00:00
-- url     : https://prove2.me/theorems/1e0c1ae4-3210-517f-924c-c0a3b23c388b
-- title:
--   ReflectedBandIntegralSub
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.reflectedBandIntegralSub (b : ℝ) (hb : 0<b) (f : ℝ→ℝ) :
    (∫ y in Ioo (0:ℝ) b,f (b-y))=∫ y in Ioo (0:ℝ) b,f y := by sorry
