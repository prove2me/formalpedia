-- Prove2me | Theorems.hex_32.hex_2d.Thm_TwoMachines_eq_of_halted
-- name    : TwoMachines.eq_of_halted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T20:52:54.69921+00:00
-- url     : https://prove2.me/theorems/322d6b08-d5f4-479a-a72a-136cc0826803
-- title:
--   Two Machines: eq of halted
-- statement:
--   If M is halted after i steps and reaches the halted configuration c after n steps, it is in c
--   after i steps already.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/TwoMachines/Main.lean#L61-L62
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/TwoMachines/Main.lean#L61-L62

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_f4.hex_f8.Def_TwoMachines_Defs
import Definitions.hex_13.hex_89.Def_Wrap_CodingExists
import Definitions.hex_4d.hex_a1.Def_CircuitLowerBound_Tab_Sound
import Definitions.hex_a9.hex_69.Def_CountKSat_Host
import Definitions.hex_44.hex_21.Def_ToTuring_Poly_Comb
import Definitions.hex_09.hex_bd.Def_ToTuring_Closure_Basic
import Definitions.hex_14.hex_15.Def_ToTuring_Closure_Cases
import Definitions.hex_2b.hex_3b.Def_ToTuring_Lib_List1b
import Definitions.hex_38.hex_51.Def_TwoMachines_Main
set_option autoImplicit false
section
section
open TwoMachines
open Turing Groundwork Wrap CircuitLowerBound.Tab
variable {M₁ M₂ : TM2ComputableAux Bool Bool}

theorem TwoMachines.eq_of_halted {M : TM2ComputableAux Bool Bool} {c₀ c : M.tm.Cfg} {i n : ℕ} (hi : ((stay M)^[i] c₀).l = none) (hin : i ≤ n) (hn : (stay M)^[n] c₀ = c) : (stay M)^[i] c₀ = c := by sorry
