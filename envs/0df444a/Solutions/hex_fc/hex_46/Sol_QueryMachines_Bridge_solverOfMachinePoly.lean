-- Prove2me | solution 1 for QueryMachines.Bridge.solverOfMachinePoly
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:42:53.766282+00:00
-- url     : https://prove2.me/submissions/1c609503-cede-45ba-8652-3cb35825e6bc

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_8d.hex_a2.Def_CountedToPadded_Defs
import Definitions.hex_14.hex_0a.Def_CountedToPadded_RunFor
import Definitions.hex_24.hex_f9.Def_CountedToPadded_TablesValue
import Definitions.hex_48.hex_f3.Def_CountedToPadded_Tables
import Definitions.hex_db.hex_bb.Def_CountedToPadded_Need
import Definitions.hex_10.hex_56.Def_CountedToPadded_Pick
import Definitions.hex_98.hex_48.Def_CountedToPadded_SolverPoly
import Definitions.hex_4a.hex_eb.Def_CountedToPadded_Levels
import Definitions.hex_e3.hex_fd.Def_QueryMachines_Runs
import Definitions.hex_a5.hex_b3.Def_CountedToPadded_Main
import Theorems.hex_f9.hex_4d.Thm_QueryMachines_Bridge_runForPoly
import Theorems.hex_f5.hex_60.Thm_QueryMachines_Bridge_solverOfMachinePolyFrom


set_option autoImplicit false
section
section
open QueryMachines QueryMachines.Bridge
namespace QueryMachines.Bridge
theorem _root_.solution : SolverOfMachinePoly := solverOfMachinePolyFrom runForPoly
end QueryMachines.Bridge
