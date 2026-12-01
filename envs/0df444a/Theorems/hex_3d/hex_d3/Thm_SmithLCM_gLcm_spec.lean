-- Prove2me | Theorems.hex_3d.hex_d3.Thm_SmithLCM_gLcm_spec
-- name    : SmithLCM.gLcm_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:04:20.698591+00:00
-- url     : https://prove2.me/theorems/3dd3d809-1566-5ca7-9998-52ffccdd3582
-- title:
--   Smith LCM: g Lcm spec
-- statement:
--   La hipótesis que `det_lcmMat` pedía, ahora demostrada.
--
--       `sum_eq_iff_sum_mul_moebius_eq` es un *si y solo si*: el lado que dice
--       `Σ_{ab=n} μ(a)·(1/b) = gLcm n` es cierto **por definición** de `gLcm`, así
--       que el otro lado --- el que necesitamos --- se obtiene con `.mpr`.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithLCM.lean#L226-L232
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithLCM.lean#L226-L232

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
import Definitions.hex_a5.hex_f7.Def_SmithLCM
set_option autoImplicit true
open Matrix
open SmithLCM
variable {R : Type*} [CommRing R]

theorem SmithLCM.gLcm_spec (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℚ) / m = ∑ d ∈ Nat.divisors m, gLcm d := by sorry
