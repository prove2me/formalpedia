-- Prove2me | Theorems.hex_23.hex_2d.Thm_PiecesCounted_trimmed_is
-- name    : PiecesCounted.trimmed_is
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T02:21:50.020112+00:00
-- url     : https://prove2.me/theorems/232d02ca-dd40-45b7-801f-36f371bfb676
-- title:
--   Pieces Counted: trimmed is
-- statement:
--   The new data have clauses (a), (b) and the sizes of (c), with the same ρ and c.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PiecesCounted/Trimmed.lean#L95-L134
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PiecesCounted/Trimmed.lean#L95-L134

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_00.hex_98.Def_PiecesCountedStatement
import Definitions.hex_3d.hex_35.Def_PiecesCounted_Sizes
import Definitions.hex_44.hex_21.Def_ToTuring_Poly_Comb
import Definitions.hex_d9.hex_e7.Def_GeneralPieces_Trim_Prog
import Mathlib.Tactic
import Definitions.hex_f3.hex_53.Def_PiecesCounted_Trimmed
set_option autoImplicit false
section
section
open PiecesCounted
open Finset Groundwork Groundwork.Prog ClauseBound.Alg

theorem PiecesCounted.trimmed_is {D : Data} {ρ : ℝ} {c : ℕ} (h : D.Is ρ c) : (trimmed D).Is ρ c := by sorry
