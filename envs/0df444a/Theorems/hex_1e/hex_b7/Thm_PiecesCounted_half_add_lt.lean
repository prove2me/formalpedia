-- Prove2me | Theorems.hex_1e.hex_b7.Thm_PiecesCounted_half_add_lt
-- name    : PiecesCounted.half_add_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T04:02:34.752912+00:00
-- url     : https://prove2.me/theorems/1eb7ed2f-9a47-49ba-8c98-e2b50adb37d7
-- title:
--   Pieces Counted: half add lt
-- statement:
--   (n − 1)/2 + N < 2^N for n ≤ N, N ≥ 1.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PiecesCounted/Half.lean#L40-L44
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PiecesCounted/Half.lean#L40-L44

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_00.hex_98.Def_PiecesCountedStatement
import Definitions.hex_ef.hex_a5.Def_PiecesCounted_Padded
import Definitions.hex_ee.hex_54.Def_PiecesCounted_PaddedData
import Definitions.hex_d0.hex_68.Def_GeneralPieces_Main
import Definitions.hex_06.hex_23.Def_ToTuring_Lib_Int
import Definitions.hex_ef.hex_a9.Def_ToTuring_Lib_Unary
import Mathlib.Tactic
import Definitions.hex_81.hex_35.Def_PiecesCounted_Half
set_option autoImplicit false
section
section
open PiecesCounted
open Finset Groundwork Groundwork.Prog ClauseBound.Alg

theorem PiecesCounted.half_add_lt {n N : ℕ} (hn : n ≤ N) (hN : 1 ≤ N) : (n - 1) / 2 + N < 2 ^ N := by sorry
