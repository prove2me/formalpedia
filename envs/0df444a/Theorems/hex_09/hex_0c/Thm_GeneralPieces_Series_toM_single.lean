-- Prove2me | Theorems.hex_09.hex_0c.Thm_GeneralPieces_Series_toM_single
-- name    : GeneralPieces.Series.toM_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T16:05:38.675024+00:00
-- url     : https://prove2.me/theorems/090c7664-420f-4267-a138-981e4bdb8239
-- title:
--   Series: to M single
-- statement:
--   The Series construction uses the to M single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Series/Rings.lean#L144-L144
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Series/Rings.lean#L144-L144

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Definitions.hex_01.hex_49.Def_GeneralPieces_Series_Rings
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.Series
open LaurentPolynomial

theorem GeneralPieces.Series.toM_single (x y : ℤ) (r : ℚ) : toM (AddMonoidAlgebra.single (x, y) r) = r • mo y x := by sorry
