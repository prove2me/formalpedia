-- Prove2me | solution 1 for CircuitLowerBound.Tab.tval1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T18:40:51.196632+00:00
-- url     : https://prove2.me/submissions/609ea19e-035c-432a-9a4e-9de96d8216d6

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_93.hex_2f.Def_CircuitLowerBound_Tab_Frame
import Mathlib.Tactic
import Definitions.hex_fd.hex_7a.Def_CircuitLowerBound_Tab_Table
import Theorems.hex_cf.hex_4e.Thm_Groundwork_length_toWord
import Theorems.hex_37.hex_fd.Thm_Groundwork_mem_words
attribute [local simp] Groundwork.length_toWord
attribute [local simp] Groundwork.mem_words



set_option autoImplicit false
section
section
open CircuitLowerBound CircuitLowerBound.Tab
open ENP Turing
variable (N : TM2ComputableAux Bool Bool)
variable {N}
namespace CircuitLowerBound.Tab
theorem _root_.solution (b t : ℕ) : tval b t 1 = t := by simp [tval]
end CircuitLowerBound.Tab
