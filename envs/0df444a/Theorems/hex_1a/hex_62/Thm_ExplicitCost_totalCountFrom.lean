-- Prove2me | Theorems.hex_1a.hex_62.Thm_ExplicitCost_totalCountFrom
-- name    : ExplicitCost.totalCountFrom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T06:27:52.442535+00:00
-- url     : https://prove2.me/theorems/1a621d87-48f9-469a-bb0b-c1f6b4574d37
-- title:
--   Explicit Cost: total Count From
-- statement:
--   `TotalCountFrom`: the cost bound of Theorem A(b) for the tower, by induction on the depth, from
--   the base (`CountBase`), the step (`CountStep`), the bound on the exponent of Ξ (`ExponentFits`) and
--   the shape of the cost recursion (`Tower.CostShape`), with C₀ = 2(c + C₄ + 1).
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/TotalCount.lean#L34-L71
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/TotalCount.lean#L34-L71

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_93.hex_f2.Def_CountedRecursion_CountBase
import Definitions.hex_72.hex_81.Def_CountedRecursion_CountStep
import Definitions.hex_3c.hex_4e.Def_Tower_Cost
import Mathlib.Tactic
import Definitions.hex_86.hex_3b.Def_CountedRecursion_TotalCount
set_option autoImplicit false
section
section
open ExplicitCost
open Levels.Gen Printed QueryMachines

theorem ExplicitCost.totalCountFrom : TotalCountFrom := by sorry
