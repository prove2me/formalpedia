-- Prove2me | Theorems.hex_2e.hex_da.Thm_PaddedDescent_F_prodL_eq
-- name    : PaddedDescent.F.prodL_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T19:47:36.634668+00:00
-- url     : https://prove2.me/theorems/2eda325c-8a79-4a7b-b7bb-d89f6c7c6de6
-- title:
--   F: prod L eq
-- statement:
--   The F construction uses the prod L eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/Fuel.lean#L66-L73
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/Fuel.lean#L66-L73

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_06.hex_23.Def_ToTuring_Lib_Int
import Definitions.hex_24.hex_a5.Def_ToTuring_Lib_List3
import Definitions.hex_b1.hex_a5.Def_ToTuring_Lib_List2
import Definitions.hex_ef.hex_a9.Def_ToTuring_Lib_Unary
import Definitions.hex_cf.hex_56.Def_ToTuring_Lib_Nat2
import Definitions.hex_5c.hex_1b.Def_ToTuring_Lib_Nat1b
import Definitions.hex_fc.hex_15.Def_PaddedDescent_F_Fuel
set_option autoImplicit false
section
section
open PaddedDescent PaddedDescent.F
open Groundwork

theorem PaddedDescent.F.prodL_eq (n : ℕ) (f : ℕ → ℤ) : prodL n f = ∏ y ∈ Finset.range n, f y := by sorry
