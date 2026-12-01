-- Prove2me | Theorems.hex_1c.hex_02.Thm_Redheffer_fila_inversa
-- name    : Redheffer.fila_inversa
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:42.834922+00:00
-- url     : https://prove2.me/theorems/1c0279df-4455-5078-8891-9bfceb7811aa
-- title:
--   Redheffer: fila inversa
-- statement:
--   Como ζ es invertible, μ·ζ=e₁ determina μ = fila 1 de ζ⁻¹ (cancelación por
--       la derecha: multiplicar ambos lados por ζ⁻¹).
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L201-L209
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L201-L209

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

theorem Redheffer.fila_inversa (N : ℕ) :
    murow N = Matrix.vecMul (fun k => if k = (0 : Fin (N + 1)) then (1 : ℤ) else 0)
      (zeta (N + 1))⁻¹ := by sorry
