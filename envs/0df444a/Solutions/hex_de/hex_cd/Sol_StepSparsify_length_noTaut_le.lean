-- Prove2me | solution 1 for StepSparsify.length_noTaut_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T06:49:49.260947+00:00
-- url     : https://prove2.me/submissions/780eb0e2-197c-49eb-9046-fffb4d54c76e

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_15.hex_ac.Def_StepSparsify_Defs
import Definitions.hex_26.hex_32.Def_StepSparsify_Walk
import Definitions.hex_3b.hex_ad.Def_SparsificationLemma_One
import Definitions.hex_61.hex_1f.Def_UniformInK_Tree_Stack
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_28.hex_78.Def_CountKSatRate_Top
import Definitions.hex_28.hex_78.Def_CountKSatRate_Top
import Definitions.hex_32.hex_c1.Def_CountKSat_Top_Count
import Definitions.hex_32.hex_c1.Def_CountKSat_Top_Count
import Definitions.hex_ec.hex_26.Def_StepSparsify_WalkCount
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open StepSparsify
open Finset Groundwork Groundwork.Prog CountKSat PaddedDescent PaddedDescent.F CountKSatRate CountKSatRate.Top ClauseBound.TopN UniformInK SparsificationLemma
open Groundwork.Sparsify (PFml leaves round)
namespace StepSparsify
theorem _root_.solution (ψ : PFml) : (noTaut ψ).length ≤ ψ.length := List.length_filter_le _ _
end StepSparsify
