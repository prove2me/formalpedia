-- Prove2me | solution 2 for BroughanRH.weil
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T21:26:16.50608+00:00
-- url     : https://prove2.me/submissions/be1062f6-8c50-429c-8d5a-b76319b50caf

import Mathlib
import Theorems.hex_f1.hex_ec.Thm_mathlib_riemannHypothesis
import Theorems.hex_22.hex_77.Thm_ConnesRZFrontier_weilPositive_iff_mathlib_RH

theorem solution :
    ∀ g : ℝ → ℂ, ConnesRZ.IsTest g → 0 ≤ (ConnesRZ.weilDistribution (ConnesRZ.conv g (ConnesRZ.starInv g))).re :=
  ConnesRZFrontier.weilPositive_iff_mathlib_RH.mpr mathlib_riemannHypothesis
