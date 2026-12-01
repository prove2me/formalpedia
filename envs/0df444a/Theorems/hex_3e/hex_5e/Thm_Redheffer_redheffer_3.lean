-- Prove2me | Theorems.hex_3e.hex_5e.Thm_Redheffer_redheffer_3
-- name    : Redheffer.redheffer_3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:07:47.102269+00:00
-- url     : https://prove2.me/theorems/3e5ee43b-ecc1-5125-9ca4-86c2ac4eef68
-- title:
--   Redheffer: redheffer 3
-- statement:
--   The Redheffer construction uses the redheffer 3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L282-L282
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L282-L282

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
set_option autoImplicit true
open Matrix
open scoped ArithmeticFunction.Moebius
open Redheffer

theorem Redheffer.redheffer_3 : (redheffer 3).det = mertens 3 := by sorry
