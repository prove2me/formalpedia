-- Prove2me | Theorems.hex_44.hex_89.Thm_Kyprianou_Ch05_atomlessOfVanishingWienerMeanV1
-- name    : Kyprianou.Ch05.atomlessOfVanishingWienerMeanV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:42:29.04412+00:00
-- url     : https://prove2.me/theorems/4489584b-f2a9-4ab1-b4eb-7d4ddedcb50e
-- title:
--   Vanishing characteristic function mean implies atomlessness
-- statement:
--   Generalise the final Wiener averaging argument of the proved Chapter 5 killed-subordinator atomlessness theorem to any measurable real random variable.
-- source:
--   Kyprianou (2006), Exercise 5.9; verified reuse bridges.

import Mathlib
import Theorems.hex_56.hex_c4.Thm_wiener_atom_sq_le_cesaro_measurable
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.atomlessOfVanishingWienerMeanV1
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z)
    (hmean : ∀ ε : ℝ≥0∞, 0 < ε → ∃ U0 : ℝ, ∀ U : ℝ, U0 ≤ U →
      (∫⁻ u in Icc (0 : ℝ) U, ENNReal.ofReal
        ((∫ ω, Real.cos (u * Z ω) ∂P)^2 +
          (∫ ω, Real.sin (u * Z ω) ∂P)^2) ∂volume) *
        (ENNReal.ofReal U)⁻¹ ≤ ε) :
    ∀ x : ℝ, P {ω | Z ω = x} = 0 := by sorry
