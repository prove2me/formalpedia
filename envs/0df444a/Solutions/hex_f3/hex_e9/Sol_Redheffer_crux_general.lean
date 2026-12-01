-- Prove2me | solution 1 for Redheffer.crux_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:08:43.342163+00:00
-- url     : https://prove2.me/submissions/cb1ac6a2-b6e8-40b5-96c9-b028896f3fee

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Theorems.hex_7e.hex_f0.Thm_Redheffer_det_zeta
import Theorems.hex_1c.hex_02.Thm_Redheffer_fila_inversa

set_option autoImplicit true
open Matrix
open scoped ArithmeticFunction.Moebius
open Redheffer
namespace Redheffer
theorem _root_.solution (N : ℕ) (u : Fin (N + 1) → ℤ) :
    ((zeta (N + 1)).updateCol 0 u).det = ∑ j, murow N j * u j := by
  rw [← Matrix.cramer_apply]
  have hunit : IsUnit (zeta (N + 1)).det := det_zeta (N + 1) ▸ isUnit_one
  have hc := Matrix.det_smul_inv_mulVec_eq_cramer (zeta (N + 1)) u hunit
  rw [det_zeta, one_smul] at hc
  rw [← hc, fila_inversa N]
  simp [Matrix.mulVec, dotProduct, Matrix.vecMul]
end Redheffer
