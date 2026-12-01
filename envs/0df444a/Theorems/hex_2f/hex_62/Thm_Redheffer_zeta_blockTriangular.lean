-- Prove2me | Theorems.hex_2f.hex_62.Thm_Redheffer_zeta_blockTriangular
-- name    : Redheffer.zeta_blockTriangular
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:25.165874+00:00
-- url     : https://prove2.me/theorems/2f625935-5e88-5c34-a309-8b83685b3646
-- title:
--   Redheffer: zeta block Triangular
-- statement:
--   ζ es triangular superior: i∣j ⟹ i≤j, luego bajo la diagonal todo es 0.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L54-L61
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L54-L61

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

theorem Redheffer.zeta_blockTriangular (N : ℕ) : (zeta N).BlockTriangular id := by sorry
