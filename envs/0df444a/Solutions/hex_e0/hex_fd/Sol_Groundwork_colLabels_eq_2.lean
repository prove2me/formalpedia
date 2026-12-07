-- Prove2me | solution 2 for Groundwork.colLabels_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:22:36.634981+00:00
-- url     : https://prove2.me/submissions/9a895484-691b-4438-bc59-700c6a476f20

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
theorem solution (n i : ℕ) : colLabels n i = sparseLab (false, false) n i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
