-- Prove2me | Theorems.hex_20.hex_d5.Thm_PaddedDescent_F_Mark_Size_mu_comm
-- name    : PaddedDescent.F.Mark.Size.mu_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T01:43:26.269486+00:00
-- url     : https://prove2.me/theorems/20d5bd81-c8fa-46b1-afdd-99ca7ee0c71d
-- title:
--   Size: mu comm
-- statement:
--   The number that a profile prescribes for two nodes does not depend on their order.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/MarkSize.lean#L270-L270
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/MarkSize.lean#L270-L270

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Definitions.hex_70.hex_50.Def_PaddedDescent_F_MarkDeg
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Definitions.hex_0b.hex_18.Def_PaddedDescent_F_MarkSize
set_option autoImplicit false
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.Mark PaddedDescent.F.Mark.Size
open Groundwork Groundwork.Prog Finset
variable {g n : ℕ} {Ls : List Fml}

theorem PaddedDescent.F.Mark.Size.mu_comm (y a b i : ℕ) : mu g Ls y a b i = mu g Ls y b a i := by sorry
