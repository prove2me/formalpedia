-- Prove2me | Theorems.hex_1b.hex_68.Thm_RecursionToBound_sup_toFinset_eq
-- name    : RecursionToBound.sup_toFinset_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:57:04.396976+00:00
-- url     : https://prove2.me/theorems/1b68f859-a396-42db-975f-a543866a3f1e
-- title:
--   Recursion To Bound: sup to Finset eq
-- statement:
--   A supremum over the members of a list is the maximum of a list.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionToBound/Cert/Numbers.lean#L124-L127
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionToBound/Cert/Numbers.lean#L124-L127

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_12.hex_be.Def_RecursionToBound_Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.ByContra
import Definitions.hex_d7.hex_a1.Def_RecursionToBound_Cert_Numbers
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
attribute [local fun_prop] Groundwork.PolyT.map


set_option autoImplicit false
section
section
open RecursionToBound
open Finset SparsificationLemma

theorem RecursionToBound.sup_toFinset_eq (f : ℕ → ℕ) (l : List ℕ) : l.toFinset.sup f = (l.map f).foldr max 0 := by sorry
