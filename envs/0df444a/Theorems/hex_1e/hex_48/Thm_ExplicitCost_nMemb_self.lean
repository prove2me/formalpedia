-- Prove2me | Theorems.hex_1e.hex_48.Thm_ExplicitCost_nMemb_self
-- name    : ExplicitCost.nMemb_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T06:06:24.436508+00:00
-- url     : https://prove2.me/theorems/1e48a1d6-2e9c-4dfc-8c38-af0c6cc71302
-- title:
--   Explicit Cost: n Memb self
-- statement:
--   Each node has g grid points.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/SquareGrid.lean#L26-L26
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/SquareGrid.lean#L26-L26

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_fa.hex_3d.Def_CountedRecursion_RecursionDefs
import Definitions.hex_58.hex_d7.Def_CountedRecursion_SquareGrid
import Theorems.hex_43.hex_63.Thm_SingleBitPieces_Level_Presents_nMemb_self

set_option autoImplicit false
section
section
open ExplicitCost
open ClauseBound.Alg

theorem ExplicitCost.nMemb_self (g : ℕ) (tr : Bool) : nMemb g g tr = g := by sorry
