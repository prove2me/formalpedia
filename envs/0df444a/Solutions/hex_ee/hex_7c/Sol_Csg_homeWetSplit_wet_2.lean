-- Prove2me | solution 2 for Csg.homeWetSplit_wet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:40:58.275336+00:00
-- url     : https://prove2.me/submissions/6f3647f5-e624-41e7-840f-b1cc885294df

import Definitions.hex_94.hex_eb.Def_Csg_Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Definitions.hex_ab.hex_36.Def_Csg_SkirmishFeint
set_option autoImplicit true
open Csg
theorem solution (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    homeWetSplit p hp0 hp1 .wet = ENNReal.ofReal (1 - p) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
