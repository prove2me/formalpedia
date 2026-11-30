-- Prove2me | Theorems.hex_03.hex_de.Thm_VariableBound_Net_Prof_card_tset_le
-- name    : VariableBound.Net.Prof.card_tset_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:45:25.201353+00:00
-- url     : https://prove2.me/theorems/03de351b-92f9-4699-ba5b-a64174b539e9
-- title:
--   Prof: card tset le
-- statement:
--   If the data are well formed, an object o (o below the number of objects) of kind κ touches at
--   most k + κ nodes.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/Prof.lean#L92-L94
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/Prof.lean#L92-L94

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
import Theorems.hex_92.hex_5f.Thm_PaddedDescent_F_Mark_Prof_card_tset_le
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
section
open VariableBound VariableBound.Net VariableBound.Net.Prof
open Groundwork Groundwork.Prog Groundwork.Grid PaddedDescent.F Finset
open PaddedDescent.F.Mark (Cl qv vio WfL occ nProf)

theorem VariableBound.Net.Prof.card_tset_le {k g n : ℕ} {D : Dat} (h : WfD k n D) {o : ℕ} (ho : o < (objs D).length) :
    (tset g n D o).card ≤ k + (obAt D o).1 := by sorry
