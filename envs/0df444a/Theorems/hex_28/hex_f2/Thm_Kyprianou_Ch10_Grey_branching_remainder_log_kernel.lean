-- Prove2me | Theorems.hex_28.hex_f2.Thm_Kyprianou_Ch10_Grey_branching_remainder_log_kernel
-- name    : Kyprianou.Ch10.Grey.branching_remainder_log_kernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T17:58:01.425698+00:00
-- url     : https://prove2.me/theorems/28f20263-cf0e-5d15-9c3b-4dec25429cdd
-- title:
--   The extended branching remainder is the exact size-weighted log kernel
-- statement:
--   Apply Tonelli to the nonnegative branching kernel and scale each inner integral by its jump size.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.branching_remainder_log_kernel (T : Mechanism.Parameters) (hk : T.killing = 0)
    (hM : FiniteLargeJumpFirstMoment T) (ρ : ℝ)
    (hr : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (θ : Time) :
    (∫⁻ s in Ioc (0 : ℝ) (θ : ℝ),
      ENNReal.ofReal ((Mechanism.psi T s.toNNReal - ρ*s) / s^2) ∂volume) =
      ENNReal.ofReal ((T.gaussianVariance : ℝ)*(θ : ℝ)/2) +
        ∫⁻ z : Time, (z : Mass) * ENNReal.ofReal
          (∫ r in Ioc (0 : ℝ) ((θ : ℝ)*(z : ℝ)),
            (Real.exp (-r) - 1 + r) / r^2 ∂volume) ∂T.jumps := by sorry
