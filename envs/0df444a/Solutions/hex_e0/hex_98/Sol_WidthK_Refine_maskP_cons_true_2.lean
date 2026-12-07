-- Prove2me | solution 2 for WidthK.Refine.maskP_cons_true
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:42:13.650562+00:00
-- url     : https://prove2.me/submissions/680aef62-77a1-43e6-8566-e646a2e9a599

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_9f.hex_43.Def_SparsifyWidthK_Interfaces
import Definitions.hex_46.hex_88.Def_StepMachines_Math_SparsifyProg
import Definitions.hex_46.hex_88.Def_StepMachines_Math_SparsifyProg
import Mathlib.Data.List.Nodup
import Definitions.hex_9b.hex_3e.Def_SparsifyWidthK_Refine
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all


set_option autoImplicit false
section
open WidthK WidthK.Refine
open Finset Groundwork Groundwork.Sparsify WidthK.Prog
theorem solution (m : List Bool) (a : PLit) (C : PCl) : maskP (true :: m) (a :: C) = a :: maskP m C := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
