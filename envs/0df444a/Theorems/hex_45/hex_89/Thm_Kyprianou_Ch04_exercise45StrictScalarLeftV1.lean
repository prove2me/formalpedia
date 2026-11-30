-- Prove2me | Theorems.hex_45.hex_89.Thm_Kyprianou_Ch04_exercise45StrictScalarLeftV1
-- name    : Kyprianou.Ch04.exercise45StrictScalarLeftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T09:15:27.20663+00:00
-- url     : https://prove2.me/theorems/458956ec-84b7-490a-a1d4-5988ea9b99c3
-- title:
--   Strict scalar threshold tends to closed threshold from below
-- statement:
--   Strict threshold indicators converge from the left to the closed threshold indicator.
-- source:
--   Kyprianou Exercise 4.5

import Mathlib
open Filter Set Topology
set_option autoImplicit false

/-- The strict scalar threshold tends to its closed version from below. -/
theorem Kyprianou.Ch04.exercise45StrictScalarLeftV1 (x y a : ℝ) :
    Tendsto (fun r : ℝ => if r < x then y else 0) (nhdsWithin a (Iio a))
      (nhds (if a ≤ x then y else 0)) := by
  sorry
