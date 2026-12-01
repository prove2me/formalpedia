-- Prove2me | solution 1 for Redheffer.suma_a_mertens
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:07:48.495507+00:00
-- url     : https://prove2.me/submissions/4c934bf6-78b9-4d28-83c1-bb5002ded4eb

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Theorems.hex_bc.hex_88.Thm_Redheffer_range_a_Icc2
import Theorems.hex_06.hex_48.Thm_Redheffer_mertens_peel

set_option autoImplicit true
open Matrix
open scoped ArithmeticFunction.Moebius
open Redheffer
namespace Redheffer
theorem _root_.solution (N : ℕ) :
    (∑ j : Fin (N + 1), (if j = 0 then (0 : ℤ) else murow N j)) = mertens (N + 1) - 1 := by
  unfold murow
  rw [Fin.sum_univ_succ]
  have h0 : (if (0 : Fin (N + 1)) = 0 then (0 : ℤ) else μ (((0 : Fin (N + 1)) : ℕ) + 1)) = 0 := by
    simp
  have hstep : ∀ i : Fin N,
      (if (Fin.succ i : Fin (N + 1)) = 0 then (0 : ℤ)
       else μ (((Fin.succ i : Fin (N + 1)) : ℕ) + 1)) = μ ((i : ℕ) + 2) := by
    intro i
    rw [if_neg (Fin.succ_ne_zero i), Fin.val_succ]
  rw [h0]
  simp_rw [hstep]
  rw [Fin.sum_univ_eq_sum_range (fun i => (μ (i + 2) : ℤ))]
  rw [range_a_Icc2, mertens_peel]
  ring
end Redheffer
