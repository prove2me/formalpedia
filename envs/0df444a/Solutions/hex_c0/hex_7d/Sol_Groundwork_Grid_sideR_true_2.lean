-- Prove2me | solution 2 for Groundwork.Grid.sideR_true
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:53:46.940481+00:00
-- url     : https://prove2.me/submissions/e6bce7be-b841-451c-874a-457e5787209a

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_07.hex_59.Def_StepMachines_Math_CutWord
import Definitions.hex_e6.hex_04.Def_StepMachines_Math_Digits
import Definitions.hex_da.hex_57.Def_StepMachines_Prog_Brute
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_8a.hex_0d.Def_StepMachines_Math_SideCodes
set_option autoImplicit false
section
section
open Groundwork Groundwork.Grid
open Finset
theorem solution (g n : ℕ) (Rm : Inst (Fin (g * g)) (List Bool)) : sideR g true n Rm = trInst (sideR g false n Rm) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
