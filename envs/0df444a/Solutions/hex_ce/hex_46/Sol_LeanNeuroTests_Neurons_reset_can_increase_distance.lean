-- Prove2me | solution 1 for LeanNeuroTests.Neurons.reset_can_increase_distance
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:52:50.418509+00:00
-- url     : https://prove2.me/submissions/886e5e11-199d-4917-b4da-a093a7516e32

import Definitions.hex_06.hex_cf.Def_LeanNeuro_EmulationModels

open LeanNeuro.Neurons
open LeanNeuroTests.Neurons

theorem solution :
    |LIF.step exampleLIF (49 / 100) 1 - LIF.step exampleLIF (51 / 100) 1| >
      |(49 / 100 : ℚ) - 51 / 100| := by
  norm_num [LIF.step, Leaky.step, exampleLIF, halfLeak]
