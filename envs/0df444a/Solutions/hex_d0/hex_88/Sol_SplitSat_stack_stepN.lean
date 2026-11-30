-- Prove2me | solution 1 for SplitSat.stack_stepN
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:41:37.762303+00:00
-- url     : https://prove2.me/submissions/26ff723f-4523-4756-aee0-bfc6aa433498

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d1.hex_4e.Def_SplitSat_Defs
import Definitions.hex_0d.hex_c8.Def_SplitSat_Leaf
import Mathlib.Tactic
import Definitions.hex_8d.hex_43.Def_SplitSat_Sizes
import Theorems.hex_83.hex_2b.Thm_SplitSat_round_stepN_iterate
import Theorems.hex_09.hex_31.Thm_Groundwork_PolyT_fst
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_a2.hex_01.Thm_WidthK_InvK_step
attribute [local fun_prop] Groundwork.PolyT.fst
attribute [local fun_prop] Groundwork.PolyT.map



set_option autoImplicit false
section
section
open SplitSat
open Groundwork Groundwork.Prog Groundwork.Sparsify
namespace SplitSat
theorem _root_.solution (step : Fml → Option (Fml × Fml)) (u : List Unit) (i : ℕ) (x : Fml) :
    ((Sparsify.round (stepN step))^[i] ([((u, x) : NFml)], [])).1 = ((Sparsify.round step)^[i] ([x], [])).1.map fun y => ((u, y) : NFml) :=
  congrArg Prod.fst (round_stepN_iterate step u i ([x], []))
end SplitSat
