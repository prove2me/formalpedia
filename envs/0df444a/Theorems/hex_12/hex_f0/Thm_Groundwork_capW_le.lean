-- Prove2me | Theorems.hex_12.hex_f0.Thm_Groundwork_capW_le
-- name    : Groundwork.capW_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T16:15:54.5422+00:00
-- url     : https://prove2.me/theorems/12f0fcb9-486d-4665-a340-08ef9bc45e2d
-- title:
--   Groundwork: cap W le
-- statement:
--   A name has at most 4n bits.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Math/Sparse.lean#L256-L259
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Math/Sparse.lean#L256-L259

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_0d.hex_26.Def_StepMachines_Prog_GridDefs
import Definitions.hex_35.hex_4d.Def_StepMachines_Math_CodeMore
import Definitions.hex_ac.hex_9c.Def_StepMachines_Math_Sparse
set_option autoImplicit false
section
section
open Groundwork
open Finset
open Groundwork.Prog (tb capW)

theorem Groundwork.capW_le {n c : ℕ} (hn : 1 ≤ n) (hc : c ≤ n) : capW n c ≤ 4 * n := by sorry
