-- Prove2me | solution 1 for PolishSpace.of_compactSpace_of_secondCountableTopology
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:20:55.974061+00:00
-- url     : https://prove2.me/submissions/04a395ca-f219-4ade-bfde-d92240513668

import Definitions.hex_20.hex_39.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F000

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology


theorem solution {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X] : PolishSpace X := by
  let := TopologicalSpace.metrizableSpaceMetric X
  infer_instance
