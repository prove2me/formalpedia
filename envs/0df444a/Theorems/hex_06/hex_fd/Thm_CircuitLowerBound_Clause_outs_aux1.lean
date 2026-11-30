-- Prove2me | Theorems.hex_06.hex_fd.Thm_CircuitLowerBound_Clause_outs_aux1
-- name    : CircuitLowerBound.Clause.outs_aux1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T21:55:16.689185+00:00
-- url     : https://prove2.me/theorems/06fd139a-e487-4821-a7cb-9320dca8a74b
-- title:
--   Clause: outs aux1
-- statement:
--   The Clause construction uses the outs aux1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Circ/Clause.lean#L691-L693
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Circ/Clause.lean#L691-L693

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_54.hex_f4.Def_CircuitLowerBound_Circ_Blocks
import Definitions.hex_b5.hex_df.Def_ToTuring_Poly_Sat
import Definitions.hex_c2.hex_c4.Def_ToTuring_Poly_Words
import Mathlib.Tactic
import Definitions.hex_81.hex_5b.Def_CircuitLowerBound_Circ_Clause
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
attribute [local fun_prop] Groundwork.PolyT.map


set_option autoImplicit false
section
section
open CircuitLowerBound CircuitLowerBound.Clause
open ENP Groundwork CircuitLowerBound.Blocks
variable {α : Type} [Enc α]

theorem CircuitLowerBound.Clause.outs_aux1 {a bt w : α → ℕ} (h1 : PolyT a) (h2 : PolyT bt) (h3 : Unary w) :
    PolyT fun x => (List.range (w x)).map fun i => a x + 4 + 3 * bt x + 1 + 7 * i + 3 := by sorry
