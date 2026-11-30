-- Prove2me | Theorems.hex_48.hex_96.Thm_ClauseBound_Alg_Decode_decU_polyT
-- name    : ClauseBound.Alg.Decode.decU_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:15:31.956953+00:00
-- url     : https://prove2.me/theorems/48966642-8b31-42bb-a3b7-e3689c336df4
-- title:
--   Decode: dec U poly T
-- statement:
--   The reader `decU` is polynomial-time jointly in k, in unary, and the word.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Alg/Decode.lean#L75-L78
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Alg/Decode.lean#L75-L78

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_3a.hex_bc.Def_ClauseBound_Alg_Top
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Theorems.hex_41.hex_05.Thm_Groundwork_Decode_width_polyT
attribute [local fun_prop] Groundwork.Decode.width_polyT


set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Alg ClauseBound.Alg.Decode
open Groundwork CountKSat
open Groundwork.Decode (slotDec width width_polyT)
open Groundwork.DecodeK (clauseDec decK)
variable {α : Type} [Enc α]

theorem ClauseBound.Alg.Decode.decU_polyT {k : α → ℕ} {v : α → List Bool} (hk : Unary k) (hv : PolyT v) : PolyT fun x => decU (k x) (v x) := by sorry
