-- Prove2me | solution 1 for PaddedDescent.F.Mark.Val.str_st
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:56:16.09424+00:00
-- url     : https://prove2.me/submissions/6a505f93-a495-41e4-afa1-0b528b363e81

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Definitions.hex_5e.hex_7b.Def_StepMachines_Math_SatNet
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Convert
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Nodup
import Definitions.hex_46.hex_0a.Def_PaddedDescent_F_MarkVal
import Theorems.hex_a3.hex_4f.Thm_PaddedDescent_F_Mark_Val_mem_tch_of_mem_tst
import Theorems.hex_2b.hex_a2.Thm_PaddedDescent_F_Mark_Val_mark_st
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
attribute [local fun_prop] Groundwork.PolyT.map



set_option autoImplicit false
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.Mark PaddedDescent.F.Mark.Val
open Groundwork Groundwork.Prog Finset PaddedDescent.F PaddedDescent.F.Mark
variable {k g n β b : ℕ} {Ls : List Fml} {y : ℕ}
namespace PaddedDescent.F.Mark.Val
theorem _root_.solution (σ : ℕ → Bool) (P : Finset ℕ) (a a' i : ℕ) :
    str g n Ls a a' i (st g n Ls σ P a) = (tst g n Ls a a' i).map fun e => decide (e ∈ P) := by
  unfold str
  exact List.map_congr_left fun e he => mark_st σ P (mem_tch_of_mem_tst he)
end PaddedDescent.F.Mark.Val
