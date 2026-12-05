-- Prove2me | Theorems.hex_1f.hex_27.Thm_Kyprianou_Ch08_StageB_large_negative_jump_log_moment_local_integrability
-- name    : Kyprianou.Ch08.StageB.large_negative_jump_log_moment_local_integrability
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:38:32.62545+00:00
-- url     : https://prove2.me/theorems/1f273cb7-7bf3-5304-b2d8-6d0de8ead486
-- title:
--   Large negative jumps with a logarithmic moment have locally integrable exponent quotient
-- statement:
--   For a finite reflected large-jump measure supported on b at least one and having an integrable logarithm, the integral over b of (1-exp(-b*v))/v is interval integrable from zero to every positive endpoint.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter Function
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.large_negative_jump_log_moment_local_integrability (J : Measure ℝ) [IsFiniteMeasure J]
    (hSupp : ∀ᵐ b ∂J, 1 ≤ b) (hLog : Integrable Real.log J) :
    ∀ u : ℝ, 0 < u →
      IntervalIntegrable (fun v : ℝ => ∫ b, (1 - Real.exp (-b*v))/v ∂J) volume 0 u := by sorry
