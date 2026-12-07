-- Prove2me | Theorems.hex_03.hex_09.Thm_Kyprianou_Ch10_LampertiRepair_finite_occupation_and_laplace_limit_force_zero_population
-- name    : Kyprianou.Ch10.LampertiRepair.finite_occupation_and_laplace_limit_force_zero_population
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:03:09.95249+00:00
-- url     : https://prove2.me/theorems/0309c02c-9698-51e6-9ad7-5dd49e870c35
-- title:
--   Finite occupation and a limiting positive-parameter Laplace test force the mass to tend to zero
-- statement:
--   Finite occupation gives arbitrarily late small observations. The Laplace limit must be one, and any fixed positive mass gives a test bounded strictly below one.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.finite_occupation_and_laplace_limit_force_zero_population (Y : Time → Mass) (q : Time) (hq : 0 < q)
    (hInt : (∫⁻ s in Ici (0 : ℝ), Y s.toNNReal ∂volume) ≠ ⊤)
    (L : ℝ) (hL : Tendsto (fun t => (expNegMass q (Y t)).toReal) atTop (𝓝 L)) :
    L = 1 ∧ Tendsto Y atTop (𝓝 0) := by sorry
