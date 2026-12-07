-- Prove2me | Theorems.hex_0c.hex_fc.Thm_Kyprianou_Ch10_Grey_lower_cutoff_nonnegative_integral_limit
-- name    : Kyprianou.Ch10.Grey.lower_cutoff_nonnegative_integral_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T14:01:25.161247+00:00
-- url     : https://prove2.me/theorems/0cfc8ef0-d4f8-5e91-a56e-596e17aed44c
-- title:
--   A decreasing cutoff exhausts the nonnegative integral
-- statement:
--   Use the measure with the integrand as density and continuity from below on the expanding intervals.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem Kyprianou.Ch10.Grey.lower_cutoff_nonnegative_integral_limit {ι : Type} [Preorder ι] [IsCountablyGenerated (atTop : Filter ι)]
    (R : ℝ → ℝ≥0∞) (a : ℝ) (v : ι → ℝ)
    (hv : ∀ t, 0 ≤ v t) (hm : Antitone v) (hlim : Tendsto v atTop (nhds 0))
    [NeBot (atTop : Filter ι)] :
    Tendsto
      (fun t => ∫⁻ s in Ioc (v t) a, R s ∂volume)
      atTop (nhds (∫⁻ s in Ioc (0 : ℝ) a, R s ∂volume)) := by sorry
