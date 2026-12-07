-- Prove2me | Theorems.hex_03.hex_4d.Thm_Kyprianou_Ch10_Grey_normalized_laplace_deficit_from_cumulant_slope
-- name    : Kyprianou.Ch10.Grey.normalized_laplace_deficit_from_cumulant_slope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:48:44.716188+00:00
-- url     : https://prove2.me/theorems/034d28e0-cb1f-5331-910f-0d61354a1cd3
-- title:
--   The cumulant slope gives the normalized Laplace deficit
-- statement:
--   Factor the deficit ratio into the two exponential secants and the ratio of cumulant to initial parameter. Both secants tend to the positive initial mass and cancel.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.normalized_laplace_deficit_from_cumulant_slope (x : Time) (hx : 0 < x) (φ : Time → Time) (v : ℝ)
    (hφ : Tendsto φ (nhdsWithin (0 : Time) (Ioi 0)) (nhdsWithin (0 : Time) (Ioi 0)))
    (hv : Tendsto (fun q : Time => (φ q : ℝ) / (q : ℝ)) (nhdsWithin (0 : Time) (Ioi 0)) (nhds v)) :
    Tendsto (fun q : Time =>
      (1 - Real.exp (-((φ q : ℝ) * (x : ℝ)))) /
      (1 - Real.exp (-((q : ℝ) * (x : ℝ)))))
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds v) := by sorry
