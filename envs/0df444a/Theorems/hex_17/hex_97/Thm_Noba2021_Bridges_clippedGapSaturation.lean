-- Prove2me | Theorems.hex_17.hex_97.Thm_Noba2021_Bridges_clippedGapSaturation
-- name    : Noba2021.Bridges.clippedGapSaturation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:42:50.658409+00:00
-- url     : https://prove2.me/theorems/179778c0-7325-5aa7-a7e3-6faf8d8e18ae
-- title:
--   One-sided reflected cash differences saturate at the incoming gap
-- statement:
--   The difference of positive parts increases from zero to the full gap as the running extremum crosses the interval.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.clippedGapSaturation (m d : ℝ) (hd : 0 ≤ d) :
    let E := max 0 m - max 0 (m-d);
    E ∈ Icc 0 d ∧ (m ≤ 0 → E = 0) ∧ (d ≤ m → E = d) ∧
      Monotone (fun u : ℝ => max 0 u-max 0 (u-d)) := by sorry
