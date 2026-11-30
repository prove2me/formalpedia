-- Prove2me | Theorems.hex_45.hex_de.Thm_PaddedDescent_F_Mark_Size_abs_boole_le
-- name    : PaddedDescent.F.Mark.Size.abs_boole_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:32:21.782195+00:00
-- url     : https://prove2.me/theorems/45ded224-89bd-4f7c-b86c-a0fd49619f0d
-- title:
--   Size: abs boole le
-- statement:
--   A number that is 0 or 1 is at most 1 in absolute value.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/MarkSize.lean#L340-L341
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/MarkSize.lean#L340-L341

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Definitions.hex_70.hex_50.Def_PaddedDescent_F_MarkDeg
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Definitions.hex_0b.hex_18.Def_PaddedDescent_F_MarkSize
import Theorems.hex_54.hex_a2.Thm_Groundwork_Prog_Count_abs_boole_le

set_option autoImplicit false
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.Mark PaddedDescent.F.Mark.Size
open Groundwork Groundwork.Prog Finset
variable {g n : ℕ} {Ls : List Fml}

theorem PaddedDescent.F.Mark.Size.abs_boole_le (p : Prop) [Decidable p] : |if p then (1 : ℤ) else 0| ≤ 1 := by sorry
