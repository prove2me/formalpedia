-- Prove2me | Theorems.hex_2c.hex_0b.Thm_CountKSat_ProgC_mem_taut
-- name    : CountKSat.ProgC.mem_taut
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T20:07:09.245501+00:00
-- url     : https://prove2.me/theorems/2c0bbff5-efd8-4c2d-9886-eea3179febfd
-- title:
--   Prog C: mem taut
-- statement:
--   The members of `taut n`.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CountKSat/ProgC.lean#L123-L125
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CountKSat/ProgC.lean#L123-L125

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_4b.hex_54.Def_CountKSat_Interfaces
import Definitions.hex_20.hex_83.Def_SparsifyWidthK_ProgMain
import Definitions.hex_ed.hex_33.Def_SparsifyWidthK_SetAlg
import Definitions.hex_a5.hex_05.Def_SparsifyWidthK_Step
import Definitions.hex_dc.hex_ca.Def_SparsifyWidthK_Thresholds
import Definitions.hex_9b.hex_3e.Def_SparsifyWidthK_Refine
import Mathlib.Tactic.Ring
import Definitions.hex_97.hex_51.Def_CountKSat_ProgC
set_option autoImplicit false
section
section
open CountKSat
open Finset Groundwork Groundwork.Prog Groundwork.Sparsify WidthK WidthK.Prog
open CountKSat.ProgC
variable {θ : ℕ → ℕ} {k D T q leafB : ℕ} {Ok : Finset (Finset PLit) → Prop}
  {Node : Finset (Finset PLit) → Finset (Finset PLit) → ℕ → ℕ → Prop}

theorem CountKSat.ProgC.mem_taut {n : ℕ} {C : PCl} : C ∈ taut n ↔ ∃ i < n, C = [(i, true), (i, false)] := by sorry
