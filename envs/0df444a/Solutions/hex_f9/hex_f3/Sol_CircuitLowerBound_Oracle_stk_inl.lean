-- Prove2me | solution 1 for CircuitLowerBound.Oracle.stk_inl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T17:58:06.244706+00:00
-- url     : https://prove2.me/submissions/912e57dc-9e9f-4711-8933-72b316750b27

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_bb.hex_c5.Def_CircuitLowerBound_InterfacesPolyT
import Definitions.hex_b6.hex_b8.Def_ToTuring_TM_Run
import Mathlib.Tactic
import Definitions.hex_09.hex_25.Def_CircuitLowerBound_Oracle_Machine

set_option autoImplicit false
section
section
open CircuitLowerBound CircuitLowerBound.Oracle
open ENP Turing Groundwork.TM
variable (M : TM2ComputableAux Bool Bool)
variable {M}
namespace CircuitLowerBound.Oracle
theorem _root_.solution (T : ∀ k, List (M.tm.Γ k)) (n : NS → List Bool) (k : M.tm.K) : stk M T n (.inl k) = T k := rfl
end CircuitLowerBound.Oracle
