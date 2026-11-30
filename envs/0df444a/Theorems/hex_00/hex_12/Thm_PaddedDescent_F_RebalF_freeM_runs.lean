-- Prove2me | Theorems.hex_00.hex_12.Thm_PaddedDescent_F_RebalF_freeM_runs
-- name    : PaddedDescent.F.RebalF.freeM_runs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T23:48:08.420683+00:00
-- url     : https://prove2.me/theorems/0012c3ef-6c62-4d1d-91d0-9e9c3133213f
-- title:
--   Rebal F: free M runs
-- statement:
--   The Rebal F construction uses the free M runs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/RebalF.lean#L28-L29
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/RebalF.lean#L28-L29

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

theorem PaddedDescent.F.RebalF.freeM_runs {α β : Type} (f : α → β) (a : α) : (freeM f).Runs a 0 0 (f a) := by sorry
