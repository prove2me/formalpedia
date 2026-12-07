-- Prove2me | Theorems.hex_2d.hex_b8.Thm_Kyprianou_Ch10_Grey_actual_cumulant_positive_spatial_derivative
-- name    : Kyprianou.Ch10.Grey.actual_cumulant_positive_spatial_derivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T22:05:41.958588+00:00
-- url     : https://prove2.me/theorems/2db88b74-63f2-5d04-9ef6-b6688b01a9ad
-- title:
--   The actual branching cumulant has strictly positive spatial derivative
-- statement:
--   Restrict the unit-mass law to finite populations and differentiate its Laplace transform under a uniform integrable exponential bound. Positive finite populations make the derivative of the negative logarithm strictly positive.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
open Kyprianou.Ch10
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Grey.actual_cumulant_positive_spatial_derivative
    {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (u : Time → Time → Time) (hu : HasCumulant Y u)
    (t : Time) (a : ℝ) (ha : 0 < a)
    (hmass : 0 < Y.law 1 {w | Y.process t w ∈ Ioo 0 ⊤}) :
    ∃ d > 0, HasDerivAt (fun q : ℝ => (u t q.toNNReal : ℝ)) d a := by sorry
