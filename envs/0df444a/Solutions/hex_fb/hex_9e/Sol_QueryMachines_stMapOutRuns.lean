-- Prove2me | solution 1 for QueryMachines.stMapOutRuns
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:11:20.258308+00:00
-- url     : https://prove2.me/submissions/e32c51a5-50ca-424c-bebb-76ba0d965bdf

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_4b.hex_5d.Def_QueryMachines_CombRunsStatement
import Definitions.hex_e3.hex_fd.Def_QueryMachines_Runs
import Mathlib.Tactic
import Definitions.hex_2f.hex_4a.Def_QueryMachines_CombRuns
import Theorems.hex_96.hex_54.Thm_QueryMachines_QueryMachine_mapOut_reaches
import Theorems.hex_3a.hex_f2.Thm_Groundwork_Stepped_mapOut_reaches


set_option autoImplicit false
section
section
open QueryMachines
open Groundwork Finset QueryMachine
namespace QueryMachines
theorem _root_.solution : StMapOutRuns := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => mapOut_reaches h
end QueryMachines
