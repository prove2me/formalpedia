-- Prove2me | solution 1 for exists_stdSimplex_of_mem_convexHull
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:01:10.876841+00:00
-- url     : https://prove2.me/submissions/f5961463-4f5d-414e-8643-d3c7ba72afe5

import Definitions.hex_d1.hex_c8.Def_SourceProof_dff54bba197203b4836dacbd
import Definitions.hex_e5.hex_81.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F000
import Definitions.hex_4c.hex_ee.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F001
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Probability.Moments.Basic
import Mathlib.Topology.UniformSpace.Cauchy

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Jonas Bayer
-/

/-!
# Komlos lemmas

-/


variable {E Ω : Type*} {mΩ : MeasurableSpace Ω}

open Filter MeasureTheory Convexity
open scoped Topology NNReal ENNReal

theorem solution {M ι : Type*} [AddCommGroup E] [Field M] [LinearOrder M]
    [IsStrictOrderedRing M] [Module M E] {s : ι → E} {x : E}
    (hx : x ∈ convexHull M (Set.range s)) :
    ∃ (w : StdSimplex M ι), x = w.weights.sum (fun i wi ↦ wi • s i) := by
  first
  | exact Prove2MeSourceProof.h_dff54bba197203b4836dacbd
  | apply Prove2MeSourceProof.h_dff54bba197203b4836dacbd <;> assumption
