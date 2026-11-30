-- Prove2me | solution 1 for BroughanRH.weil
-- status  : ACCEPTED   (prove)
-- author  : @liuyao
-- created : 2026-11-22T14:22:41.149633+00:00
-- url     : https://prove2.me/submissions/e0a90744-191b-4d3f-9cbb-9d7c7cb0628f

import Theorems.hex_d3.hex_18.Thm_riemann_hypothesis
import Theorems.hex_22.hex_77.Thm_ConnesRZFrontier_weilPositive_iff_mathlib_RH

theorem solution :
    ∀ g : ℝ → ℂ, ConnesRZ.IsTest g → 0 ≤ (ConnesRZ.weilDistribution (ConnesRZ.conv g (ConnesRZ.starInv g))).re := by
  exact ConnesRZFrontier.weilPositive_iff_mathlib_RH.mpr riemann_hypothesis
