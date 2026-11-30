-- Prove2me | Theorems.hex_3a.hex_ca.Thm_GeneralPieces_Ring_nordQ_smul
-- name    : GeneralPieces.Ring.nordQ_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T16:31:50.589461+00:00
-- url     : https://prove2.me/theorems/3aca9829-7bdf-48f9-9d22-0d6d93532527
-- title:
--   Ring: nord Q smul
-- statement:
--   The Ring construction uses the nord Q smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Ring/Bridge.lean#L137-L139
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Ring/Bridge.lean#L137-L139

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_02.hex_ab.Def_GeneralPieces_Ring_Defs
import Definitions.hex_1e.hex_37.Def_ClauseBound_Boson_Text
import Mathlib.RingTheory.Derivation.Lie
import Definitions.hex_49.hex_52.Def_GeneralPieces_Ring_Bridge
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.Ring
open AppHalfPieces MvPolynomial Finset

theorem GeneralPieces.Ring.nordQ_smul (ks : List ℤ) (q : ℚ) (f : V) : nordQ ks (q • f) = q • nordQ ks f := by sorry
