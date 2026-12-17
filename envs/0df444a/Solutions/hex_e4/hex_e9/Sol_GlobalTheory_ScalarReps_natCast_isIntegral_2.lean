-- Prove2me | solution 2 for GlobalTheory.ScalarReps.natCast_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-10T11:30:21.368007+00:00
-- url     : https://prove2.me/submissions/3693e417-3f65-4b4b-afde-ee6d60e2ce45

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) : IsIntegral ℤ (n : ℂ) := isIntegral_algebraMap (A := ℂ) (x := (n : ℤ)) |> fun h => by simpa using h
