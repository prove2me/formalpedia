-- Prove2me | Theorems.hex_48.hex_02.Thm_FixedWidth_runningTimesFromPieces
-- name    : FixedWidth.runningTimesFromPieces
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T12:09:07.766432+00:00
-- url     : https://prove2.me/theorems/48024b07-0c0c-4b94-a5f4-90e9130c6d99
-- title:
--   Fixed Width: running Times From Pieces
-- statement:
--   Theorem A, with both sentences of (c) with the printed hypotheses and quantifiers, in steps of a
--   Turing machine.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/FixedWidthSteps/Main.lean#L58-L64
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/FixedWidthSteps/Main.lean#L58-L64

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_82.hex_1a.Def_FixedWidthSteps_Numbers
import Definitions.hex_bb.hex_80.Def_FixedWidthSteps_Small
import Definitions.hex_5e.hex_27.Def_FixedWidthSteps_Hypothesis
import Definitions.hex_b0.hex_68.Def_FixedWidthSteps_Choice
import Definitions.hex_7f.hex_30.Def_FixedWidthSteps_Sentence
import Definitions.hex_9f.hex_5c.Def_PairsToBound_Pairs
import Definitions.hex_8a.hex_06.Def_PairsToBound_Width
import Definitions.hex_e3.hex_16.Def_PairsToBound_FrontEnd
import Definitions.hex_40.hex_b4.Def_PairsToBound_Exhaust
import Definitions.hex_38.hex_51.Def_TwoMachines_Main
import Definitions.hex_fb.hex_9e.Def_RecursionToBound_Main
import Definitions.hex_a6.hex_58.Def_OccurM_Main
import Definitions.hex_f3.hex_1b.Def_GeneralPieces_ThmRunningTime
import Definitions.hex_3f.hex_64.Def_FixedWidthSteps_Main
import Theorems.hex_a7.hex_70.Thm_ClausesOccur_runningTimesFromPieces

set_option autoImplicit false
section
section
open FixedWidth
open FixedWidthSteps

theorem FixedWidth.runningTimesFromPieces : RunningTimesFromPieces := by sorry
