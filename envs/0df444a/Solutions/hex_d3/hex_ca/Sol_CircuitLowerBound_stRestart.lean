-- Prove2me | solution 1 for CircuitLowerBound.stRestart
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:11:01.516536+00:00
-- url     : https://prove2.me/submissions/17f3bb29-681b-4b35-8a4c-d9be4270606f

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_18.hex_30.Def_CircuitLowerBound_Oracle_Runs
import Mathlib.Tactic
import Definitions.hex_38.hex_76.Def_CircuitLowerBound_Oracle_Restart
import Theorems.hex_dc.hex_00.Thm_CircuitLowerBound_Oracle_initList_otm
import Theorems.hex_3c.hex_21.Thm_CircuitLowerBound_Oracle_haltList_otm
import Theorems.hex_9f.hex_05.Thm_CircuitLowerBound_Oracle_time_le
import Theorems.hex_fa.hex_9d.Thm_CircuitLowerBound_Oracle_run_protocol
import Theorems.hex_9b.hex_58.Thm_Groundwork_Stepped_Reaches_iterate
import Theorems.hex_4a.hex_47.Thm_Groundwork_TM_Run_iterate
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans


set_option autoImplicit false
section
section
open CircuitLowerBound
open ENP Turing Groundwork.TM
open Oracle
namespace CircuitLowerBound
theorem _root_.solution : StRestart := by
  rintro L ⟨M, c, hfin, h⟩
  refine ⟨otm M, 2 * c + 7, fun k => ?_, fun x => ?_⟩
  · rcases k with k | j
    · exact hfin k
    · exact (inferInstance : Finite Bool)
  · obtain ⟨b, hb, hP⟩ := h x
    obtain ⟨t, ht, hr⟩ := run_protocol hP
    refine ⟨b, hb, ⟨⟨⟨t, ?_⟩, ht.trans (time_le c x.length)⟩⟩⟩
    rw [initList_otm, haltList_otm]
    exact hr.iterate
end CircuitLowerBound
