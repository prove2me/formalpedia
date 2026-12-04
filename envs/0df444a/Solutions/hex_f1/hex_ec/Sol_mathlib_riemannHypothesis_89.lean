-- Prove2me | solution 89 for mathlib_riemannHypothesis
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-04T13:09:40.187873+00:00
-- url     : https://prove2.me/submissions/c5acfc3d-2548-4f77-a459-04e18c6e1845
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_6e.hex_e6.Thm_HoltzRH_fourth_power_criterion
import Theorems.hex_71.hex_c1.Thm_HoltzRH_fourth_power_hypothesis

/-- Holtz (arXiv:2612.03144): RH follows from Theorem 1.1 and the fourth-power hypothesis (H). -/
theorem solution : RiemannHypothesis :=
  HoltzRH.fourth_power_criterion HoltzRH.fourth_power_hypothesis
