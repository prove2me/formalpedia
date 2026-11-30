-- Prove2me | solution 2 for GraphProblems.cntN_dedup
-- status  : ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-11-05T08:15:19.862335+00:00
-- url     : https://prove2.me/submissions/a814ab29-cb1a-45f8-9d61-f108ceaa4577

import Definitions.hex_b8.hex_19.Def_GraphProblems_Interfaces
import Definitions.hex_2f.hex_44.Def_GraphProblems_Engine
import Definitions.hex_bf.hex_07.Def_GraphProblems_Cert
import Definitions.hex_44.hex_04.Def_ToTuring_Poly_Range
import Definitions.hex_b3.hex_32.Def_ToTuring_Machine_EndTM
import Definitions.hex_bd.hex_59.Def_StepMachines_Prog_Sat
import Definitions.hex_d4.hex_ec.Def_StepMachines_Prog_Decode
import Definitions.hex_22.hex_42.Def_WidthK_Top_Sat
import Mathlib.Tactic
import Definitions.hex_af.hex_13.Def_GraphProblems_Sized
import Theorems.hex_ea.hex_34.Thm_Groundwork_PolyT_dedup
attribute [local fun_prop] Groundwork.PolyT.dedup

set_option autoImplicit false

open GraphProblems
open Groundwork Groundwork.Prog Groundwork.Stepped CountKSat Finset

theorem solution (N : ℕ) (ψ : Fml) : cntN N ψ.dedup = cntN N ψ := by
  unfold cntN
  exact congrArg Finset.card (Finset.filter_congr fun a _ => by simp only [List.mem_dedup])
