-- Prove2me | Theorems.hex_02.hex_21.Thm_PiecesCounted_room_eq
-- name    : PiecesCounted.room_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T01:02:14.909606+00:00
-- url     : https://prove2.me/theorems/022171a2-a381-425d-80b2-301de1e41bfd
-- title:
--   Pieces Counted: room eq
-- statement:
--   The bound on the states, multiplied out.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PiecesCounted/Sizes.lean#L171-L173
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PiecesCounted/Sizes.lean#L171-L173

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_9a.hex_9e.Def_PiecesCounted_Basic
import Definitions.hex_07.hex_a1.Def_GeneralPieces_DefGenPieces_Conv
import Mathlib.Tactic
import Definitions.hex_3d.hex_35.Def_PiecesCounted_Sizes
set_option autoImplicit false
section
section
open PiecesCounted
open Finset Groundwork Groundwork.Prog

theorem PiecesCounted.room_eq (c lam : ℕ) : room c lam = 2 ^ (c * lam) * (2 * lam) ^ c + 8 * 2 ^ (c * lam) + (2 * lam) ^ c * (2 * lam) ^ c + 16 * (2 * lam) ^ c + 64 := by sorry
