-- Prove2me | solution 1 for ExplicitCost.totalCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:57:05.067566+00:00
-- url     : https://prove2.me/submissions/dde1084a-7fab-4898-ade9-6dd8b539d413

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_93.hex_f2.Def_CountedRecursion_CountBase
import Definitions.hex_72.hex_81.Def_CountedRecursion_CountStep
import Definitions.hex_3c.hex_4e.Def_Tower_Cost
import Mathlib.Tactic
import Definitions.hex_86.hex_3b.Def_CountedRecursion_TotalCount
import Theorems.hex_1a.hex_62.Thm_ExplicitCost_totalCountFrom
import Theorems.hex_35.hex_60.Thm_ExplicitCost_countBase
import Theorems.hex_73.hex_7d.Thm_ExplicitCost_countStep
import Theorems.hex_67.hex_1e.Thm_ExplicitCost_exponentFits
import Theorems.hex_58.hex_c2.Thm_QueryMachines_Tower_costShape


set_option autoImplicit false
section
section
open ExplicitCost
open Levels.Gen Printed QueryMachines
namespace ExplicitCost
theorem _root_.solution : TotalCount := totalCountFrom countBase countStep exponentFits Tower.costShape
end ExplicitCost
