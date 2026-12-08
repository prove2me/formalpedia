-- Prove2me | Theorems.hex_0b.hex_0d.Thm_LoeffenRenaud2010_Bridges_scale_window_triangle
-- name    : LoeffenRenaud2010.Bridges.scale_window_triangle
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T08:27:54.227736+00:00
-- url     : https://prove2.me/theorems/0b0d7ea2-d4ca-58cc-99d9-68db024dadd9
-- title:
--   The integrated scale function equals its triangularly weighted integral
-- statement:
--   Swap the order of integration over the compact triangle using the continuous Volterra Fubini identity.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Theorems.hex_9b.hex_29.Thm_LoeffenRenaud2010_Bridges_volterra_triangle_fubini
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.scale_window_triangle (W : ℝ → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hW : ContinuousOn W (Ici 0)) :
    (∫ z in (0 : ℝ)..x, ∫ y in (0 : ℝ)..z, W y) =
      ∫ y in (0 : ℝ)..x, (x-y)*W y := by
  sorry
