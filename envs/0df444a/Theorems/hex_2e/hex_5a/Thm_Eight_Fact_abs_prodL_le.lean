-- Prove2me | Theorems.hex_2e.hex_5a.Thm_Eight_Fact_abs_prodL_le
-- name    : Eight.Fact.abs_prodL_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T01:16:18.245811+00:00
-- url     : https://prove2.me/theorems/2e5a6ab7-7372-443c-8126-dd8939c4d54f
-- title:
--   Fact: abs prod L le
-- statement:
--   A product of numbers in {−1, 0, 1} is at most 1 in absolute value.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/SecCrossing_Fact.lean#L149-L151
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/SecCrossing_Fact.lean#L149-L151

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

theorem Eight.Fact.abs_prodL_le {t : ℕ} {f : ℕ → ℤ} (h : ∀ s, |f s| ≤ 1) : |prodL t f| ≤ 1 := by sorry
