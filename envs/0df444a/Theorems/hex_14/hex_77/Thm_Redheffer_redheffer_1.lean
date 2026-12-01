-- Prove2me | Theorems.hex_14.hex_77.Thm_Redheffer_redheffer_1
-- name    : Redheffer.redheffer_1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:07:36.957735+00:00
-- url     : https://prove2.me/theorems/147710b6-f91d-5a05-91a9-ae092a756148
-- title:
--   Redheffer: redheffer 1
-- statement:
--   n=1, n=2, n=3: casos del teorema general (dos maneras de verlo).
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L280-L280
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L280-L280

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

theorem Redheffer.redheffer_1 : (redheffer 1).det = mertens 1 := by sorry
