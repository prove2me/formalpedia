-- Prove2me | Theorems.hex_24.hex_08.Thm_QueryMachines_Tower_Toy_size_one
-- name    : QueryMachines.Tower.Toy.size_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T22:03:10.247222+00:00
-- url     : https://prove2.me/theorems/24086498-0267-4a8a-a66a-f3b3766ce335
-- title:
--   Toy: size one
-- statement:
--   With the first result.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/Tower/Toy/Meets.lean#L32-L32
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/Tower/Toy/Meets.lean#L32-L32

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_20.hex_55.Def_Tower_Toy_Defs
import Definitions.hex_4b.hex_41.Def_Tower_Toy_Spec
import Definitions.hex_fe.hex_27.Def_Tower_Kernel
import Definitions.hex_29.hex_05.Def_Tower_TowerRuns
import Definitions.hex_8a.hex_10.Def_StepMachines_Prog_SideBasics
import Mathlib.Tactic.Ring
import Definitions.hex_be.hex_fe.Def_Tower_Toy_Meets
set_option autoImplicit false
section
section
open QueryMachines QueryMachines.Tower QueryMachines.Tower.Toy
open Groundwork Groundwork.Prog

theorem QueryMachines.Tower.Toy.size_one (l u : ℕ) : size ((l, Sum.inr (Sum.inl u)) : ℕ × Ph) = l.size + u.size + 4 := by sorry
