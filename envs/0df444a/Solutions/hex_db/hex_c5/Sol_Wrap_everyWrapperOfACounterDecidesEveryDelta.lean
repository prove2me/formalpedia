-- Prove2me | solution 1 for Wrap.everyWrapperOfACounterDecidesEveryDelta
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:56:49.556164+00:00
-- url     : https://prove2.me/submissions/c7f88a76-2a67-4333-a1e3-117d9d807792

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ab.hex_1f.Def_Wrap_Defs
import Definitions.hex_13.hex_89.Def_Wrap_CodingExists
import Definitions.hex_6d.hex_35.Def_Wrap_Sim
import Definitions.hex_15.hex_fa.Def_Wrap_FrontEnd
import Definitions.hex_a2.hex_3c.Def_Wrap_Arith
import Definitions.hex_a7.hex_9f.Def_Wrap_ArithRate
import Definitions.hex_c2.hex_b3.Def_WidthThree_Rates
import Definitions.hex_ef.hex_4a.Def_VariableBound_Paper_MainTheorem
import Definitions.hex_25.hex_0d.Def_VariableBound_Paper_Arith
import Definitions.hex_48.hex_25.Def_VariableBound_Paper_Rename_End
import Definitions.hex_a5.hex_c3.Def_Wrap_Main
import Theorems.hex_e5.hex_bc.Thm_Wrap_decidesTM_of_wraps_counter
import Theorems.hex_4c.hex_07.Thm_ClauseBound_Inst_Half_CertSmall_d
import Theorems.hex_f7.hex_86.Thm_Wrap_length_encC_pad4_le
import Theorems.hex_4b.hex_6f.Thm_Wrap_wrapped_time_le


set_option autoImplicit false
section
section
open Wrap
open Turing Groundwork
open scoped NNReal
namespace Wrap
theorem _root_.solution : EveryWrapperOfACounterDecidesEveryDelta := by
  intro pre hpre M C hM N q hW δ hδ
  obtain ⟨a, d, hL⟩ := length_encC_pad4_le
  obtain ⟨c, hc⟩ := wrapped_time_le q (9 * C) C a d (δ := (δ : ℝ)) (by exact_mod_cast hδ)
  exact ⟨c, decidesTM_of_wraps_counter hpre hM hW hL hc⟩
end Wrap
