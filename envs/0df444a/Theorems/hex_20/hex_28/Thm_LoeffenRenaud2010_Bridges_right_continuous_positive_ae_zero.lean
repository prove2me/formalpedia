-- Prove2me | Theorems.hex_20.hex_28.Thm_LoeffenRenaud2010_Bridges_right_continuous_positive_ae_zero
-- name    : LoeffenRenaud2010.Bridges.right_continuous_positive_ae_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:26:28.229521+00:00
-- url     : https://prove2.me/theorems/20283360-5886-51c1-be97-9e800547a15b
-- title:
--   Right-continuous functions that are almost everywhere zero are zero at positive points
-- statement:
--   Any nonzero value persists on a right-hand neighborhood, contradicting almost-everywhere vanishing.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.right_continuous_positive_ae_zero (R : ℝ → ℝ)
    (hR : ∀ x > 0, ContinuousWithinAt R (Ici x) x)
    (hAe : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 0)), R t = 0) :
    ∀ x > 0, R x = 0 := by
  sorry
