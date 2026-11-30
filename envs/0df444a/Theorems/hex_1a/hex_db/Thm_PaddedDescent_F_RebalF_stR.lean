-- Prove2me | Theorems.hex_1a.hex_db.Thm_PaddedDescent_F_RebalF_stR
-- name    : PaddedDescent.F.RebalF.stR
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T02:50:00.195786+00:00
-- url     : https://prove2.me/theorems/1adba316-7ece-412e-a051-802bdd6701c6
-- title:
--   Rebal F: st R
-- statement:
--   `StR`: the rebalancing `rebalF` picks the first good grouping and returns a table whose value is
--   that of the merged network, with bounds on the new label length and on the entries.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/RebalF.lean#L176-L238
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/RebalF.lean#L176-L238

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_34.hex_d5.Def_PaddedDescent_F_Table
import Definitions.hex_9f.hex_e0.Def_StepMachines_Prog_NetRun
import Definitions.hex_fa.hex_d4.Def_StepMachines_Prog_NetVal
import Definitions.hex_0d.hex_26.Def_StepMachines_Prog_GridDefs
import Definitions.hex_77.hex_85.Def_Groundwork_Net_Net
import Definitions.hex_61.hex_b9.Def_PaddedDescent_F_RebalF
set_option autoImplicit false
section
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.RebalF
open Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Stepped Finset
variable {C : Type}

theorem PaddedDescent.F.RebalF.stR : StR := by sorry
