-- Prove2me | Theorems.hex_28.hex_08.Thm_Kyprianou_Ch09_Games_discountedCandidateBeforeStopV1
-- name    : Kyprianou.Ch09.Games.discountedCandidateBeforeStopV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:42:34.979987+00:00
-- url     : https://prove2.me/theorems/28081df3-a451-5ba9-b9a0-feb51d641cdf
-- title:
--   A discounted candidate evaluated no later than its own stop
-- statement:
--   At any finite time not exceeding the stopping time, its stopped candidate process equals the unstopped candidate.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_d3.hex_d2.Def_Kyprianou_Ch09_SourceVerification

set_option autoImplicit false
open Kyprianou.Ch09.B1
open scoped NNReal

/-- Evaluating the candidate process no later than its stopping time
evaluates the unstopped candidate, including in the case of equality. -/

theorem Kyprianou.Ch09.Games.discountedCandidateBeforeStopV1 {Ω : Type}
    (X : ℝ≥0 → Ω → ℝ) (v : ℝ → ℝ)
    (q x : ℝ) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (w : Ω)
    (h : (t : WithTop ℝ≥0) ≤ τ w) :
    stoppedDiscountedValue X v q x τ t w =
      Real.exp (-q * (t : ℝ)) * v (x + X t w) := by sorry
