-- Prove2me | Theorems.hex_11.hex_af.Thm_Kyprianou_Ch09_B1_sourceRussianGameCorrectionAlgebraV1
-- name    : Kyprianou.Ch09.B1.sourceRussianGameCorrectionAlgebraV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T03:59:10.513033+00:00
-- url     : https://prove2.me/theorems/11af516e-f38e-5653-8754-7b9f1284eeca
-- title:
--   Exponential correction identity for the Russian game
-- statement:
--   Factor the discounted exponential term by separating the maximum and the drawdown.
-- source:
--   Kyprianou (2006), Chapter 9.

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
set_option autoImplicit false

/-- The discounted arbitrary-barrier correction expressed in the original
coordinates of the Esscher martingale and the running maximum. -/

theorem Kyprianou.Ch09.B1.sourceRussianGameCorrectionAlgebraV1 (q φ t X M : ℝ) :
    Real.exp (-q*t + X) * Real.exp ((1-φ)*(M-X)) =
      Real.exp (φ*X - q*t) * Real.exp ((1-φ)*M) := by sorry
