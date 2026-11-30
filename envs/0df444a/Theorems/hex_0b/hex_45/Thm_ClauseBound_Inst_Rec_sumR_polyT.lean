-- Prove2me | Theorems.hex_0b.hex_45.Thm_ClauseBound_Inst_Rec_sumR_polyT
-- name    : ClauseBound.Inst.Rec.sumR_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T00:09:35.338295+00:00
-- url     : https://prove2.me/theorems/0b45ec52-e555-4b18-a1aa-42d813d93558
-- title:
--   Rec: sum R poly T
-- statement:
--   The Rec construction uses the sum R poly T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Inst/RecArith.lean#L195-L198
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Inst/RecArith.lean#L195-L198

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

theorem ClauseBound.Inst.Rec.sumR_polyT {w : α → ℕ} {f : α → ℕ → ℤ} (hw : Unary w) (hf : PolyT fun p : α × ℕ => f p.1 (min p.2 (w p.1))) :
    PolyT fun x => sumR (w x) (f x) := by sorry
