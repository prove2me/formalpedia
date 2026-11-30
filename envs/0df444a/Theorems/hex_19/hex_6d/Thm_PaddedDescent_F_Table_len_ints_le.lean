-- Prove2me | Theorems.hex_19.hex_6d.Thm_PaddedDescent_F_Table_len_ints_le
-- name    : PaddedDescent.F.Table.len_ints_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T02:48:54.395461+00:00
-- url     : https://prove2.me/theorems/196d30a0-37ec-4e4d-bd3c-13d32d7d9c67
-- title:
--   Table: len ints le
-- statement:
--   The Table construction uses the len ints le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/Table.lean#L158-L165
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/Table.lean#L158-L165

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Definitions.hex_78.hex_27.Def_ToTuring_EncLemmas
import Definitions.hex_8a.hex_10.Def_StepMachines_Prog_SideBasics
import Definitions.hex_0d.hex_26.Def_StepMachines_Prog_GridDefs
import Definitions.hex_34.hex_d5.Def_PaddedDescent_F_Table
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.Table
open Groundwork Groundwork.Prog Finset

theorem PaddedDescent.F.Table.len_ints_le {B : ℕ} : ∀ (r : List ℤ), (∀ z ∈ r, z.natAbs ≤ 2 ^ B) → len r ≤ r.length * (3 * B + 10) + 2
  := by sorry
