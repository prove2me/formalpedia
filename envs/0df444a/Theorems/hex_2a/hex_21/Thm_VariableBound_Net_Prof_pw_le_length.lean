-- Prove2me | Theorems.hex_2a.hex_21.Thm_VariableBound_Net_Prof_pw_le_length
-- name    : VariableBound.Net.Prof.pw_le_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:45:42.034335+00:00
-- url     : https://prove2.me/theorems/2a218dc3-5a2a-446c-846a-b36e651dbdea
-- title:
--   Prof: pw le length
-- statement:
--   Step 3, «Profiles»: μ_(a,b,κ) ≤ t_(a,b,κ). Here for the numbers of P: at most as many members of
--   P have the test {a, b} as there are objects of kind κ with this test.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/Prof.lean#L243-L247
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/Prof.lean#L243-L247

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_23.hex_47.Def_VariableBound_Net_Basic
import Definitions.hex_e6.hex_04.Def_StepMachines_Math_Digits
import Definitions.hex_50.hex_61.Def_PaddedDescent_F_MarkProf
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Definitions.hex_3c.hex_f9.Def_VariableBound_Net_Prof
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_df.hex_4a.Thm_PaddedDescent_F_Mark_Prof_pw_le_length
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
section
open VariableBound VariableBound.Net VariableBound.Net.Prof
open Groundwork Groundwork.Prog Groundwork.Grid PaddedDescent.F Finset
open PaddedDescent.F.Mark (Cl qv vio WfL occ nProf)

theorem VariableBound.Net.Prof.pw_le_length (g n : ℕ) (D : Dat) (P : Finset ℕ) (a b κ : ℕ) : pw g n D P a b κ ≤ (tst g n D a b κ).length := by sorry
