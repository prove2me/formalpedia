-- Prove2me | Theorems.hex_0f.hex_25.Thm_Eight_Fact_abs_botAt_le
-- name    : Eight.Fact.abs_botAt_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T02:53:10.224207+00:00
-- url     : https://prove2.me/theorems/0f25da1d-cac3-449f-a162-1238ece255f7
-- title:
--   Fact: abs bot At le
-- statement:
--   The factor of a block in the second function is in {−1, 0, 1}.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/SecCrossing_Fact.lean#L161-L165
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/SecCrossing_Fact.lean#L161-L165

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_29.hex_cb.Def_Eight_SecCrossing_FactDefs
import Definitions.hex_62.hex_e1.Def_Eight_SecCrossing_Blocks
import Definitions.hex_a7.hex_33.Def_Eight_SecCrossing_Chunk
import Definitions.hex_07.hex_d6.Def_Eight_SecCrossing_MulOut
import Mathlib.Tactic
import Definitions.hex_7b.hex_a8.Def_Eight_SecCrossing_Fact
set_option autoImplicit false
section
section
open Eight
open Groundwork Groundwork.Prog PaddedDescent.F Finset
open Eight.Fact

theorem Eight.Fact.abs_botAt_le (tr : Bool) (Q w a b : List Bool) (s : ℕ) : |botAt tr Q w a b s| ≤ 1 := by sorry
