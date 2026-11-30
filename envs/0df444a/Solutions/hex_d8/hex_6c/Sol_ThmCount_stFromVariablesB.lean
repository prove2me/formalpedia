-- Prove2me | solution 1 for ThmCount.stFromVariablesB
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:25:50.638999+00:00
-- url     : https://prove2.me/submissions/d0e675d8-e17c-4d11-8048-71b11611dfb3

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_06.hex_ca.Def_ThmCount_Defs
import Definitions.hex_1c.hex_ce.Def_ThmCount_FrontEnd
import Definitions.hex_e7.hex_99.Def_ThmCount_Rates
import Definitions.hex_a5.hex_c3.Def_Wrap_Main
import Mathlib.Tactic
import Definitions.hex_6f.hex_94.Def_ThmCount_Main
import Theorems.hex_65.hex_99.Thm_ThmCount_wrapper_counts
import Theorems.hex_e0.hex_ac.Thm_ThmCount_time_cast
import Theorems.hex_4c.hex_07.Thm_ClauseBound_Inst_Half_CertSmall_d
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Theorems.hex_80.hex_02.Thm_ThmCount_stInputLength
import Theorems.hex_b9.hex_0c.Thm_ThmCount_stRates


set_option autoImplicit false
section
section
open ThmCount
open Turing Groundwork PaperSentences
namespace ThmCount
theorem _root_.solution : StFromVariablesB := fun M C hM pre hpre N q hW => by
  obtain ⟨a, d, hl⟩ := stInputLength
  obtain ⟨C', hC'⟩ := stRates C q a d
  exact ⟨C', _, wrapper_counts hl hM hpre hW, fun n hn => (time_cast C q a d n).trans (hC' n hn)⟩
end ThmCount
