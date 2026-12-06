-- Prove2me | Theorems.hex_11.hex_35.Thm_Kyprianou_Ch09_Games_bvIntegerDivergenceExtendsToPhysicalTimeV1
-- name    : Kyprianou.Ch09.Games.bvIntegerDivergenceExtendsToPhysicalTimeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:08:21.398149+00:00
-- url     : https://prove2.me/theorems/1135ec99-eb7a-5b25-abc8-f4794b0dbda4
-- title:
--   A BV integer-time divergence extends to physical time
-- statement:
--   For a path given by linear drift minus increasing losses, integer-time divergence to plus infinity implies the same continuous-time divergence.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semiring

open Filter
open scoped NNReal
set_option autoImplicit false

/-- An increasing-loss path with linear nonnegative drift cannot dip more
than one drift unit below its value at the next integer. Integer-time
divergence therefore extends to physical time. -/

theorem Kyprianou.Ch09.Games.bvIntegerDivergenceExtendsToPhysicalTimeV1 (X S : ℝ≥0 → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hX : ∀ t : ℝ≥0, X t = d * (t:ℝ) - S t)
    (hS : Monotone S)
    (hT : Tendsto (fun n : ℕ => X (n:ℝ≥0)) atTop atTop) :
    Tendsto X atTop atTop := by sorry
