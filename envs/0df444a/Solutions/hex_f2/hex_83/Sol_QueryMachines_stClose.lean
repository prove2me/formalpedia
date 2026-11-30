-- Prove2me | solution 1 for QueryMachines.stClose
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T17:05:54.07948+00:00
-- url     : https://prove2.me/submissions/1be85488-e4a9-4584-8582-8db0673bedfb

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_a5.hex_82.Def_QueryMachines_Kernel
import Definitions.hex_8d.hex_f5.Def_StepMachines_Prog_Stepped
import Mathlib.Tactic
import Definitions.hex_e3.hex_fd.Def_QueryMachines_Runs
import Theorems.hex_86.hex_ab.Thm_QueryMachines_QueryMachine_Reaches_mono
import Theorems.hex_98.hex_b7.Thm_QueryMachines_QueryMachine_Runs_mono
import Theorems.hex_67.hex_cb.Thm_QueryMachines_QueryMachine_WithinFrom_mono
import Theorems.hex_73.hex_a2.Thm_QueryMachines_QueryMachine_Within_mono
import Theorems.hex_b3.hex_a9.Thm_QueryMachines_QueryMachine_sum_map_unitCost
import Theorems.hex_73.hex_da.Thm_QueryMachines_QueryMachine_reaches_of_close
import Theorems.hex_60.hex_b4.Thm_QueryMachines_QueryMachine_close_reaches
import Theorems.hex_24.hex_b0.Thm_Groundwork_Stepped_Reaches_mono
import Theorems.hex_5c.hex_d1.Thm_Groundwork_Stepped_Runs_mono
import Theorems.hex_b3.hex_da.Thm_Groundwork_TM_Frag_Within_mono


set_option autoImplicit false
section
section
open QueryMachines
open Groundwork QueryMachine
namespace QueryMachines
theorem _root_.solution : StClose := fun _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun h => let ⟨own, L, hr, hle⟩ := reaches_of_close h; ⟨own, L, hr, by rw [sum_map_unitCost]; exact hle⟩,
   fun ⟨own, L, hr, hle⟩ => (close_reaches hr).mono (by rw [sum_map_unitCost] at hle; exact hle) le_rfl⟩
end QueryMachines
