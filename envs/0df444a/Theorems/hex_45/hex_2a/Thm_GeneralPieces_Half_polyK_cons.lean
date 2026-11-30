-- Prove2me | Theorems.hex_45.hex_2a.Thm_GeneralPieces_Half_polyK_cons
-- name    : GeneralPieces.Half.polyK_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T20:23:24.954441+00:00
-- url     : https://prove2.me/theorems/452ad74b-ab43-4f5c-9832-db8a1c5aeeb3
-- title:
--   Half: poly K cons
-- statement:
--   The Half construction uses the poly K cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Half/List.lean#L93-L94
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Half/List.lean#L93-L94

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_19.hex_a4.Def_GeneralPieces_Ring_Op
import Definitions.hex_90.hex_13.Def_ClauseBound_Boson_HalfList
import Definitions.hex_10.hex_a4.Def_GeneralPieces_Half_List
set_option autoImplicit false
section
section
open GeneralPieces
open AppHalfPieces MvPolynomial Finset GeneralPieces.Ring
open GeneralPieces.Half

theorem GeneralPieces.Half.polyK_cons (k : ℤ × List ℕ → ℚ) (c : ℤ × List ℕ) (A : ClauseBound.Boson.FA) : polyK k (c :: A) = k c • tpow (ptn c.2) + polyK k A := by sorry
