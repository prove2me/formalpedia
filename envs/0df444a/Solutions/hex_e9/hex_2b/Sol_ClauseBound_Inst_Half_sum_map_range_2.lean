-- Prove2me | solution 2 for ClauseBound.Inst.Half.sum_map_range
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:34:21.538491+00:00
-- url     : https://prove2.me/submissions/0ae66218-ce1c-49a3-9154-2152b3341f3f

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_a2.hex_c9.Def_ClauseBound_Part_ListP
import Definitions.hex_54.hex_18.Def_ClauseBound_Part_Bits
import Definitions.hex_bc.hex_9d.Def_ClauseBound_Boson_Basic
import Definitions.hex_fc.hex_15.Def_PaddedDescent_F_Fuel
import Definitions.hex_01.hex_3e.Def_ClauseBound_Inst_HalfPart
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_fa.hex_16.Thm_Groundwork_PolyT_sum
attribute [local fun_prop] Groundwork.PolyT.map
attribute [local fun_prop] Groundwork.PolyT.sum


set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Inst ClauseBound.Inst.Half
open Groundwork PaddedDescent.F ClauseBound.Part Partitions Finset
theorem solution (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
