-- Prove2me | Theorems.hex_3b.hex_33.Thm_Kyprianou_Ch10_Grey_branching_remainder_compensated
-- name    : Kyprianou.Ch10.Grey.branching_remainder_compensated
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T13:49:24.605492+00:00
-- url     : https://prove2.me/theorems/3b33d647-153e-5520-a478-84e34d8e84c8
-- title:
--   The branching remainder has a completely compensated Lévy integral
-- statement:
--   Subtract the proved finite origin slope, compensate the large jumps using the finite first moment, and keep the Gaussian term and nonnegative kernel.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.branching_remainder_compensated (T : Mechanism.Parameters) (hk : T.killing = 0)
    (hM : FiniteLargeJumpFirstMoment T) (ρ : ℝ)
    (hr : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (q : Time) :
    let f := fun z : Time => Real.exp (-((q : ℝ)*(z : ℝ))) - 1 + (q : ℝ)*(z : ℝ)
    Integrable f T.jumps ∧
      Mechanism.psi T q - ρ*(q : ℝ) =
        (T.gaussianVariance : ℝ)*(q : ℝ)^2/2 + ∫ z, f z ∂T.jumps ∧
      0 ≤ Mechanism.psi T q - ρ*(q : ℝ) := by sorry
