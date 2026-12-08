-- Prove2me | solution 2 for VariableBound.Net.Tests.capD_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:40:44.627536+00:00
-- url     : https://prove2.me/submissions/abc2c6b8-9622-4c7a-8337-f0af5ff820ac

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_23.hex_47.Def_VariableBound_Net_Basic
import Definitions.hex_7c.hex_a4.Def_VariableBound_Net_Rank
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Definitions.hex_6b.hex_9f.Def_VariableBound_Net_Tests
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
section
open VariableBound VariableBound.Net VariableBound.Net.Tests
open Groundwork Groundwork.Prog Finset
variable {k g n : ℕ} {D : Dat}
theorem solution (y a b : ℕ) : capD g n D y a b = ∑ κ ∈ range 2, cw (tst g n D a b κ).length (mu g D y a b κ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
