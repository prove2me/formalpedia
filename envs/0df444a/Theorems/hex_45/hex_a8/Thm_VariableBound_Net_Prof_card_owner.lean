-- Prove2me | Theorems.hex_45.hex_a8.Thm_VariableBound_Net_Prof_card_owner
-- name    : VariableBound.Net.Prof.card_owner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:45:28.253323+00:00
-- url     : https://prove2.me/theorems/45a8e91c-db7e-4242-9205-9e8991d30ede
-- title:
--   Prof: card owner
-- statement:
--   If 0 < g and the data are well formed, exactly one node below g owns an object o (o below the
--   number of objects).
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/Prof.lean#L119-L140
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/Prof.lean#L119-L140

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
import Theorems.hex_f6.hex_ab.Thm_Groundwork_PolyT_filter
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_86.hex_7f.Thm_PaddedDescent_F_Mark_Prof_card_owner
attribute [local fun_prop] Groundwork.PolyT.filter
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
section
open VariableBound VariableBound.Net VariableBound.Net.Prof
open Groundwork Groundwork.Prog Groundwork.Grid PaddedDescent.F Finset
open PaddedDescent.F.Mark (Cl qv vio WfL occ nProf)

theorem VariableBound.Net.Prof.card_owner {k g n : ℕ} {D : Dat} (hg : 0 < g) (h : WfD k n D) {o : ℕ} (ho : o < (objs D).length) :
    ((range g).filter fun a => ownB g n D o a = true).card = 1 := by sorry
