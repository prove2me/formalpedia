-- Prove2me | solution 1 for P2M_BN___apply_a711fad19abf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:55:53.840709+00:00
-- url     : https://prove2.me/submissions/ae8552c1-8416-4712-888c-2e1fdae93993

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
attribute [local simp] BN.v_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (i j : Fin 3) :
    𝒜 t q i j =
      (if i = j then (1 : ℝ) else 0) + ∑ r, q r * v (t r) i * v (t r) j := by
  simp [𝒜, Matrix.add_apply, Matrix.one_apply]
  rw [Matrix.sum_apply]
  simp [Matrix.smul_apply, vecMulVec_apply, mul_assoc]
end BN
