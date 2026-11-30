-- Prove2me | solution 15 for mathlib_riemannHypothesis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T21:26:06.188166+00:00
-- url     : https://prove2.me/submissions/692fdab6-49a3-4eff-af23-2bf4ebefda0a

import Mathlib
import Theorems.hex_f8.hex_9b.Thm_BroughanRH_weil
import Theorems.hex_22.hex_77.Thm_ConnesRZFrontier_weilPositive_iff_mathlib_RH

theorem solution : RiemannHypothesis :=
  ConnesRZFrontier.weilPositive_iff_mathlib_RH.mp BroughanRH.weil
