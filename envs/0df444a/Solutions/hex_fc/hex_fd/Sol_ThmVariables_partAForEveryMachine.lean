-- Prove2me | solution 1 for ThmVariables.partAForEveryMachine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T12:45:58.112665+00:00
-- url     : https://prove2.me/submissions/4c6231eb-782e-4dcc-aa82-43c43310f29b

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_5c.hex_d5.Def_ThmVariables_Defs
import Definitions.hex_29.hex_99.Def_ThmVariables_Bound
import Definitions.hex_e1.hex_57.Def_ThmVariables_PartA
import Definitions.hex_59.hex_8b.Def_ThmVariables_EveryMachine
import Definitions.hex_a5.hex_b3.Def_CountedToPadded_Main
import Definitions.hex_fb.hex_9e.Def_RecursionToBound_Main
import Definitions.hex_a6.hex_41.Def_ThmVariables_Main
import Theorems.hex_59.hex_ce.Thm_QueryMachines_Bridge_solverOfMachineLevels
import Theorems.hex_40.hex_ed.Thm_RecursionToBound_thmVariablesAForEveryMachine
import Theorems.hex_d5.hex_ea.Thm_ThmVariables_partAForEveryMachineFrom


set_option autoImplicit false
section
section
open ThmVariables
open QueryMachines.Bridge
namespace ThmVariables
theorem _root_.solution : PartAForEveryMachine := partAForEveryMachineFrom solverOfMachineLevels RecursionToBound.thmVariablesAForEveryMachine
end ThmVariables
