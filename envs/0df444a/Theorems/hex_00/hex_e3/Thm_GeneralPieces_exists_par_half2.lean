-- Prove2me | Theorems.hex_00.hex_e3.Thm_GeneralPieces_exists_par_half2
-- name    : GeneralPieces.exists_par_half2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:42:07.645889+00:00
-- url     : https://prove2.me/theorems/00e33d2d-e3e5-4777-a709-84e054e00466
-- title:
--   General Pieces: exists par half2
-- statement:
--   For suitable constants the pieces with ρ = 1/√2, as programs, have the parameters (1/√2, c), and
--   the constants are large enough at every length.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Half/Spec.lean#L115-L118
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Half/Spec.lean#L115-L118

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_b4.hex_b9.Def_GeneralPieces_Half_Consts
import Definitions.hex_de.hex_18.Def_GeneralPieces_Half_Size
import Definitions.hex_d9.hex_e7.Def_GeneralPieces_Trim_Prog
import Definitions.hex_a6.hex_db.Def_ClauseBound_Inst_HalfAll
import Definitions.hex_fc.hex_5b.Def_GeneralPieces_Half_Spec
set_option autoImplicit false
section
section
open GeneralPieces
open Groundwork Groundwork.Prog PaddedDescent.F ClauseBound.Alg ClauseBound.Inst.Rec ClauseBound.Inst.Half Finset

theorem GeneralPieces.exists_par_half2 (hPF : AppHalfPieces.PieceFacts) :
    ∃ c₀ c : ℕ, ClauseBound.Gen.Par (halfF c₀ c) (1 / Real.sqrt 2) c ∧ ∀ lam : ℕ, 1 ≤ lam → Cst c₀ c lam := by sorry
