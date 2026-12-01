-- Prove2me | Theorems.hex_14.hex_47.Thm_Smith_diagPhi_mul_zeta
-- name    : Smith.diagPhi_mul_zeta
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:53.319327+00:00
-- url     : https://prove2.me/theorems/144726ea-6f5e-5239-a3bc-5ff2221e4606
-- title:
--   Smith: diag Phi mul zeta
-- statement:
--   diagPhi · ζ escala cada fila d por φ(d+1) — solo la escala si d+1 divide j+1
--       (herencia de la estructura de ζ).
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L46-L60
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L46-L60

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Definitions.hex_e6.hex_5b.Def_SmithDeterminant
set_option autoImplicit true
open Matrix Redheffer
open Smith

theorem Smith.diagPhi_mul_zeta (N : ℕ) (d j : Fin N) :
    (diagPhi N * zeta N) d j
      = if (d : ℕ) + 1 ∣ (j : ℕ) + 1 then (Nat.totient ((d : ℕ) + 1) : ℤ) else 0 := by sorry
