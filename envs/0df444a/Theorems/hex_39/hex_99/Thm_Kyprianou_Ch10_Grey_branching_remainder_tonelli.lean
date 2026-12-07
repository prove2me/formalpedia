-- Prove2me | Theorems.hex_39.hex_99.Thm_Kyprianou_Ch10_Grey_branching_remainder_tonelli
-- name    : Kyprianou.Ch10.Grey.branching_remainder_tonelli
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T15:51:18.918649+00:00
-- url     : https://prove2.me/theorems/39997531-9bdb-5fa1-b0eb-5064b6e56085
-- title:
--   The integrated branching remainder has an extended Tonelli formula
-- statement:
--   Fully compensate the branching measure and interchange the time and jump integrals using nonnegativity and sigma finiteness.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.branching_remainder_tonelli (T : Mechanism.Parameters) (hk : T.killing = 0)
    (hM : FiniteLargeJumpFirstMoment T) (ρ : ℝ)
    (hr : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (θ : Time) :
    (∫⁻ s in Ioc (0 : ℝ) (θ : ℝ),
      ENNReal.ofReal ((Mechanism.psi T s.toNNReal - ρ*s) / s^2) ∂volume) =
      ENNReal.ofReal ((T.gaussianVariance : ℝ)*(θ : ℝ)/2) +
        ∫⁻ z : Time, ∫⁻ s in Ioc (0 : ℝ) (θ : ℝ),
          ENNReal.ofReal ((Real.exp (-(s*(z : ℝ))) - 1 + s*(z : ℝ)) / s^2) ∂volume ∂T.jumps := by sorry
