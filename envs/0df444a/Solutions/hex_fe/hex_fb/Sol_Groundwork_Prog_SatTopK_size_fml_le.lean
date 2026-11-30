-- Prove2me | solution 1 for Groundwork.Prog.SatTopK.size_fml_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T15:59:50.007738+00:00
-- url     : https://prove2.me/submissions/6df2479d-7e29-4dbb-b5f0-599d066b4023

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_04.hex_b7.Def_StepMachines_Prog_Count
import Definitions.hex_64.hex_17.Def_StepMachines_Prog_Walk
import Definitions.hex_df.hex_52.Def_StepMachines_Prog_Comb
import Definitions.hex_d4.hex_ec.Def_StepMachines_Prog_Decode
import Definitions.hex_bd.hex_59.Def_StepMachines_Prog_Sat
import Definitions.hex_70.hex_17.Def_StepMachines_Math_SparsifyTree
import Definitions.hex_72.hex_33.Def_KSatStatement
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_bd.hex_59.Def_StepMachines_Prog_Sat
import Definitions.hex_bd.hex_59.Def_StepMachines_Prog_Sat
import Definitions.hex_22.hex_42.Def_WidthK_Top_Sat
import Theorems.hex_35.hex_5e.Thm_Groundwork_Prog_size_list_le
import Theorems.hex_e0.hex_ba.Thm_Groundwork_Prog_size_lit_le


set_option autoImplicit false
section
open Groundwork Groundwork.Prog Groundwork.Prog.SatTopK
open Groundwork.Sparsify (leaves)
namespace Groundwork.Prog.SatTopK
theorem _root_.solution {k : ℕ} {x : Fml} {m n : ℕ} (hm : x.length ≤ m) (hx : ∀ C ∈ x, C.length ≤ k ∧ ∀ l ∈ C, l.1 < n) :
    size x ≤ m * (k * (n + 2 + 1) + 1 + 1) + 1 :=
  size_list_le hm fun C hC => size_list_le (hx C hC).1 fun l hl => size_lit_le ((hx C hC).2 l hl)
end Groundwork.Prog.SatTopK
