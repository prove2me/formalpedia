-- Prove2me | solution 1 for WidthThree.everyDeltaAMachine_of_subexpTM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T18:55:36.592927+00:00
-- url     : https://prove2.me/submissions/bac28834-e1fc-4e90-9352-f261f07468ae

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_29.hex_49.Def_ThreeSatRateStatement
import Definitions.hex_eb.hex_83.Def_ThmEveryDeltaStatement
import Definitions.hex_52.hex_7a.Def_PaperSentencesStatement
import Definitions.hex_29.hex_9d.Def_MainTheoremFormsStatement
import Definitions.hex_36.hex_bf.Def_PaddedDescent_RateLemmas
import Definitions.hex_25.hex_0d.Def_VariableBound_Paper_Arith
import Definitions.hex_2d.hex_10.Def_ToTuring_EndLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_c2.hex_b3.Def_WidthThree_Rates

set_option autoImplicit false
section
section
open WidthThree
open Turing
open scoped NNReal
namespace WidthThree
theorem _root_.solution (h : Sat3.SubexpTM) : Sat3.ThmEveryDelta := by
  intro δ hδ
  obtain ⟨M, hfin, hM⟩ := h
  obtain ⟨c, hc⟩ := hM ⟨δ, hδ.le⟩ hδ
  refine ⟨M, c, hfin, fun n φ hφ => ?_⟩
  obtain ⟨b, hb, hr⟩ := hc n φ hφ
  exact ⟨b, _, hb, Nat.floor_le (by positivity), hr⟩
end WidthThree
