-- Prove2me | Theorems.hex_04.hex_20.Thm_GeneralPieces_Dual_sgn_mul_self
-- name    : GeneralPieces.Dual.sgn_mul_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T20:35:29.235805+00:00
-- url     : https://prove2.me/theorems/0420f1ba-353a-471b-8fb7-1a053ce6f076
-- title:
--   Dual: sgn mul self
-- statement:
--   The Dual construction uses the sgn mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Ring/Dual.lean#L296-L303
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Ring/Dual.lean#L296-L303

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_19.hex_a4.Def_GeneralPieces_Ring_Op
import Definitions.hex_13.hex_45.Def_ClauseBound_Boson_Dual
import Definitions.hex_ac.hex_88.Def_GeneralPieces_Ring_Dual
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.Dual
open Finset MvPolynomial AppHalfPieces

theorem GeneralPieces.Dual.sgn_mul_self (μ : List ℕ+) : sgn μ * sgn μ = 1 := by sorry
