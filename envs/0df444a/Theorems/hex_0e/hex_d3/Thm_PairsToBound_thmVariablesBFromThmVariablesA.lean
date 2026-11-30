-- Prove2me | Theorems.hex_0e.hex_d3.Thm_PairsToBound_thmVariablesBFromThmVariablesA
-- name    : PairsToBound.thmVariablesBFromThmVariablesA
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T02:11:40.786572+00:00
-- url     : https://prove2.me/theorems/0ed3fbbd-4ae0-4aef-89ae-86673a5c9de6
-- title:
--   Pairs To Bound: thm Variables BFrom Thm Variables A
-- statement:
--   Existence and the main statement in one: for every machine with finite alphabets and the
--   conclusion of Theorem D (a) there are a machine that tries all assignments, a front end, a test and
--   a machine that chooses between the two machines, as in Step 6 of Appendix D; and every such choice
--   meets the bound of Theorem D (b).
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/PairsToBound/Main.lean#L89-L96
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/PairsToBound/Main.lean#L89-L96

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_6c.hex_4a.Def_PairsToBound_Defs
import Definitions.hex_9f.hex_5c.Def_PairsToBound_Pairs
import Definitions.hex_d8.hex_3a.Def_PairsToBound_Arith
import Definitions.hex_8a.hex_06.Def_PairsToBound_Width
import Definitions.hex_e3.hex_16.Def_PairsToBound_FrontEnd
import Definitions.hex_40.hex_b4.Def_PairsToBound_Exhaust
import Definitions.hex_38.hex_51.Def_TwoMachines_Main
import Definitions.hex_25.hex_0d.Def_VariableBound_Paper_Arith
import Definitions.hex_b9.hex_1d.Def_UniformInK_Top_Time
import Definitions.hex_f3.hex_1b.Def_GeneralPieces_ThmRunningTime
import Definitions.hex_6d.hex_35.Def_Wrap_Sim
import Definitions.hex_09.hex_bd.Def_ToTuring_Closure_Basic
import Definitions.hex_5c.hex_a4.Def_PairsToBound_Main
set_option autoImplicit false
section
section
open PairsToBound
open Turing Groundwork PaddedDescent.F ClauseBound.Alg Wrap TwoMachines MainTheoremForms VariableBound.Paper
open Sat3 (CNF)

theorem PairsToBound.thmVariablesBFromThmVariablesA : ThmVariablesBFromThmVariablesA := by sorry
