-- Prove2me | solution 2 for ClauseBound.Inst.Half.sum_toFinset_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:37:48.877677+00:00
-- url     : https://prove2.me/submissions/e0ee2cce-91c1-4d65-8106-fc4939ef5212

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_99.hex_6f.Def_ClauseBound_Inst_HalfTab
import Definitions.hex_fa.hex_d5.Def_ClauseBound_Boson_Size
import Definitions.hex_42.hex_96.Def_PaddedDescent_F_LenList
import Definitions.hex_67.hex_33.Def_ClauseBound_Inst_HalfTabSpec
import Theorems.hex_ea.hex_34.Thm_Groundwork_PolyT_dedup
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_fa.hex_16.Thm_Groundwork_PolyT_sum
attribute [local fun_prop] Groundwork.PolyT.dedup
attribute [local fun_prop] Groundwork.PolyT.map
attribute [local fun_prop] Groundwork.PolyT.sum


set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Inst ClauseBound.Inst.Half
open Finset Groundwork PaddedDescent.F ClauseBound.Inst.Rec ClauseBound.Boson
theorem solution (π : List ℕ) (g : ℕ → ℤ) : ∑ l ∈ (π : Multiset ℕ).toFinset, g l = (π.dedup.map g).sum := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
