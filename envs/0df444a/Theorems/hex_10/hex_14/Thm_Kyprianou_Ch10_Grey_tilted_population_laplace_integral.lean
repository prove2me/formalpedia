-- Prove2me | Theorems.hex_10.hex_14.Thm_Kyprianou_Ch10_Grey_tilted_population_laplace_integral
-- name    : Kyprianou.Ch10.Grey.tilted_population_laplace_integral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T12:54:59.196225+00:00
-- url     : https://prove2.me/theorems/1014aecc-b754-5376-82dd-0c4919bd4dcc
-- title:
--   The tilted population Laplace transform is an exponentially weighted first moment
-- statement:
--   Evaluate the with-density integral against the actual original law. Multiplying the density and the bounded Laplace kernel gives the stated real first-moment integral.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)

theorem Kyprianou.Ch10.Grey.tilted_population_laplace_integral {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (ρ : ℝ) (x t θ : Time)
    (hx : 0 < x) (hI : Integrable (fun w => (Y.process t w).toReal) (Y.law x)) :
    (∫⁻ w, expNegMass θ (Y.process t w) ∂
      (Y.law x).withDensity (populationDensity Y ρ x t)) =
      ENNReal.ofReal (Real.exp (ρ*(t : ℝ)) / (x : ℝ) *
        ∫ w, (Y.process t w).toReal * Real.exp (-(θ : ℝ) * (Y.process t w).toReal) ∂Y.law x) := by sorry
