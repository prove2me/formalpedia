-- Prove2me | Theorems.hex_1b.hex_43.Thm_Redheffer_vecMul_mu_zeta
-- name    : Redheffer.vecMul_mu_zeta
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:42.412747+00:00
-- url     : https://prove2.me/theorems/1b4385b9-808c-5ce3-b991-a0b4c6d04210
-- title:
--   Redheffer: vec Mul mu zeta
-- statement:
--   μ·ζ = e₁ como ecuación de VECTOR FILA — la traducción matricial de
--       Σ_{d∣k} μ(d) = [k=1]. Para TODO n.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L186-L197
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L186-L197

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

theorem Redheffer.vecMul_mu_zeta (N : ℕ) :
    Matrix.vecMul (murow N) (zeta (N + 1)) = fun k => if k = 0 then (1 : ℤ) else 0 := by sorry
