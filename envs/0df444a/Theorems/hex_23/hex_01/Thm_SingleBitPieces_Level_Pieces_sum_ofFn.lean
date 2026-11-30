-- Prove2me | Theorems.hex_23.hex_01.Thm_SingleBitPieces_Level_Pieces_sum_ofFn
-- name    : SingleBitPieces.Level.Pieces.sum_ofFn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T00:28:50.656657+00:00
-- url     : https://prove2.me/theorems/2301fd5f-3fae-4346-b40c-91c230a6566a
-- title:
--   Pieces: sum of Fn
-- statement:
--   A sum over θ ∈ {0,1}^c, written as functions, is the sum over the words of c bits.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/SingleBitPieces/Level/Pieces.lean#L32-L36
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/SingleBitPieces/Level/Pieces.lean#L32-L36

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_48.hex_6f.Def_Paper_SecCrossing_Crossing
import Definitions.hex_fc.hex_15.Def_PaddedDescent_F_Fuel
import Definitions.hex_44.hex_1f.Def_SingleBitPieces_SecCrossing_PolyA
import Definitions.hex_c1.hex_1c.Def_ToTuring_Lib_Table
import Definitions.hex_92.hex_bc.Def_SingleBitPieces_SecNetworks_LemGrouping
import Definitions.hex_73.hex_1d.Def_Paper_SecLevel_Recursion
import Definitions.hex_91.hex_61.Def_ClauseBound_Alg_Grid
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Mathlib.Tactic
import Definitions.hex_a5.hex_04.Def_SingleBitPieces_Level_Pieces
set_option autoImplicit false
section
section
open SingleBitPieces SingleBitPieces.Level
open Groundwork Groundwork.Prog Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet Finset
open SingleBitPieces.Level.Pieces

theorem SingleBitPieces.Level.Pieces.sum_ofFn (c : ℕ) (G : List Bool → ℤ) : ∑ θ : Fin c → Bool, G (List.ofFn θ) = ∑ w ∈ words c, G w := by sorry
