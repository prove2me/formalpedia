-- Prove2me | Theorems.hex_1a.hex_bb.Thm_CountKSat_StepCount_holds_negU
-- name    : CountKSat.StepCount.holds_negU
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T19:54:49.11219+00:00
-- url     : https://prove2.me/theorems/1abb1554-2927-4909-bf63-ebb80be84e96
-- title:
--   Step Count: holds neg U
-- statement:
--   The unit clauses `negU H` hold under an assignment b exactly if b makes no literal of H true.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CountKSat/StepCount.lean#L60-L64
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CountKSat/StepCount.lean#L60-L64

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_4b.hex_54.Def_CountKSat_Interfaces
import Definitions.hex_20.hex_83.Def_SparsifyWidthK_ProgMain
import Definitions.hex_9b.hex_3e.Def_SparsifyWidthK_Refine
import Definitions.hex_9b.hex_3e.Def_SparsifyWidthK_Refine
import Mathlib.Tactic.Tauto
import Definitions.hex_87.hex_3d.Def_CountKSat_StepCount
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all


set_option autoImplicit false
section
open CountKSat
open Finset Groundwork Groundwork.Prog Groundwork.Sparsify WidthK WidthK.Prog
open CountKSat.StepCount

theorem CountKSat.StepCount.holds_negU (b : ℕ → Bool) (H : PCl) : Holds (fun l => b l.1 = l.2) (negU H) ↔ ¬ ∃ l ∈ H, b l.1 = l.2 := by sorry
