-- Prove2me | Theorems.hex_29.hex_23.Thm_SparsificationLemma_Mach_len_node_le
-- name    : SparsificationLemma.Mach.len_node_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T04:05:42.301046+00:00
-- url     : https://prove2.me/theorems/2923c496-8328-439b-b061-a787fc1712e2
-- title:
--   Mach: len node le
-- statement:
--   The word of a node with the bounds of `UniformInK.StTreeU` has length at most `nodeLen k n m`.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Mach/Len.lean#L48-L56
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Mach/Len.lean#L48-L56

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_79.hex_93.Def_SparsificationLemma_Mach_Walk
import Definitions.hex_54.hex_69.Def_SparsificationLemma_Side
import Definitions.hex_50.hex_3e.Def_UniformInK_Tree_Tree
import Definitions.hex_10.hex_b5.Def_UniformInK_Spars_Main
import Definitions.hex_c1.hex_0f.Def_UniformInK_Top_Leaves
import Definitions.hex_3f.hex_52.Def_UniformInK_Top_Budget
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_4c.hex_23.Def_ClauseBound_Alg_End
import Definitions.hex_4f.hex_f8.Def_PaddedDescent_F_Top
import Definitions.hex_26.hex_bf.Def_CountKSatRate_Leaf
import Definitions.hex_26.hex_bf.Def_CountKSatRate_Leaf
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Definitions.hex_e1.hex_dc.Def_SparsificationLemma_Mach_Len
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
section
open SparsificationLemma SparsificationLemma.Mach
open Groundwork Groundwork.Prog Groundwork.Sparsify CountKSat CountKSatRate UniformInK PaddedDescent PaddedDescent.F ClauseBound.Alg SparsificationLemma.Geo

theorem SparsificationLemma.Mach.len_node_le {k n m : ℕ} {x : CNode} (a1 : x.1.length ≤ m * 2 ^ k) (a2 : x.2.length ≤ 2 * n) (a3 : ∀ C ∈ x.1, C.length ≤ k ∧ ∀ l ∈ C, l.1 < n)
    (a4 : ∀ C ∈ x.2, C.length ≤ 2 ∧ ∀ l ∈ C, l.1 < n) : len x ≤ nodeLen k n m := by sorry
