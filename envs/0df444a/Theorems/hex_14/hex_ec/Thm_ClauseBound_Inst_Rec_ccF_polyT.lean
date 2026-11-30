-- Prove2me | Theorems.hex_14.hex_ec.Thm_ClauseBound_Inst_Rec_ccF_polyT
-- name    : ClauseBound.Inst.Rec.ccF_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T22:34:33.404929+00:00
-- url     : https://prove2.me/theorems/14ec0471-1aa5-4cfe-a1d8-f20169872c0c
-- title:
--   Rec: cc F poly T
-- statement:
--   The Rec construction uses the cc F poly T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Inst/RecArith.lean#L236-L240
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Inst/RecArith.lean#L236-L240

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_24.hex_71.Def_ClauseBound_Alg_Data
import Definitions.hex_5b.hex_f4.Def_ClauseBound_Rec_Defs
import Definitions.hex_d8.hex_24.Def_ClauseBound_Rec_CountRow
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Definitions.hex_c2.hex_31.Def_ClauseBound_Inst_RecArith
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Inst ClauseBound.Inst.Rec
open Finset Polynomial Groundwork PaddedDescent.F ClauseBound.Rec
variable {α β : Type} [Enc α] [Enc β]

theorem ClauseBound.Inst.Rec.ccF_polyT {μ t ν z n₀ r : α → ℕ} {σ : α → ℤ} {ε : α → Bool} (hμ : PolyT μ) (ht : Unary t) (hσ : PolyT σ) (hν : PolyT ν)
    (hz : Unary z) (hn : Unary n₀) (hε : PolyT ε) (hr : Unary r) :
    PolyT fun x => ccF (μ x) (t x) (σ x) (ν x) (z x) (n₀ x) (ε x) (r x) := by sorry
