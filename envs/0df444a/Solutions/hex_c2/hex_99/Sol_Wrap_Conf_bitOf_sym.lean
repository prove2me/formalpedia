-- Prove2me | solution 1 for Wrap.Conf.bitOf_sym
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T22:02:39.538249+00:00
-- url     : https://prove2.me/submissions/005b083d-2e34-4420-a3ed-0a108b000615

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c2.hex_9c.Def_Wrap_Coding
import Definitions.hex_4d.hex_a1.Def_CircuitLowerBound_Tab_Sound
import Definitions.hex_c1.hex_1c.Def_ToTuring_Lib_Table
import Definitions.hex_b1.hex_a5.Def_ToTuring_Lib_List2
import Definitions.hex_5d.hex_5c.Def_ToTuring_Lib_Nat1
import Mathlib.Data.Finite.Sigma
import Mathlib.Tactic.Linarith
import Definitions.hex_13.hex_89.Def_Wrap_CodingExists
import Theorems.hex_17.hex_06.Thm_Wrap_Conf_sym_injective
import Theorems.hex_7a.hex_bd.Thm_Wrap_Conf_sym_lt
import Theorems.hex_be.hex_02.Thm_Groundwork_PolyT_lookup_eq


set_option autoImplicit false
section
section
open Wrap Wrap.Conf
open Turing Groundwork CircuitLowerBound.Tab
variable (M : TM2ComputableAux Bool Bool)
variable [∀ i, Finite (M.tm.Γ i)]
namespace Wrap.Conf
theorem _root_.solution (y : M.tm.Γ M.tm.k₁) : bitOf M (sym M M.tm.k₁ y) = M.outputAlphabet y := by
  have : Nonempty (M.tm.Γ M.tm.k₁) := ⟨y⟩
  rw [bitOf, PolyT.lookup_eq _ _ (List.mem_range.2 (sym_lt M _ y))]
  exact congrArg _ (Function.leftInverse_invFun (sym_injective M _) y)
end Wrap.Conf
