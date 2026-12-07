-- Prove2me | Theorems.hex_41.hex_a4.Thm_Kyprianou_Ch10_Grey_laplace_deficit_determines_first_moment
-- name    : Kyprianou.Ch10.Grey.laplace_deficit_determines_first_moment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:48:28.493533+00:00
-- url     : https://prove2.me/theorems/41a4d1c6-ef66-53f4-9cd9-d34ca22ba87e
-- title:
--   The finite population Laplace deficit determines the first moment
-- statement:
--   A finite deficit limit yields an eventual uniform bound. Fatou gives integrability of the population and dominated convergence identifies the normalized mean.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.laplace_deficit_determines_first_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Time) (hZ : Measurable Z) (x : Time) (hx : 0 < x) (m : ℝ)
    (hlim : Tendsto (fun q : Time => (1 - ∫ w, Real.exp (-((q : ℝ) * (Z w : ℝ))) ∂P) /
        (1 - Real.exp (-((q : ℝ) * (x : ℝ)))))
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds m)) :
    Integrable (fun w => (Z w : ℝ)) P ∧ (∫ w, (Z w : ℝ) ∂P) = (x : ℝ) * m := by sorry
