-- Prove2me | solution 1 for P2M_BN___01_2071474d586f
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:05:33.182881+00:00
-- url     : https://prove2.me/submissions/0d0bb3eb-b06b-4f15-b357-1eea40bd4eb1

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_c1.hex_c9.Thm_P2M_BN___apply_a711fad19abf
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
theorem _root_.solution : 𝒜 t q 0 1 = -Real.sqrt 2 * m t q 1 := by
  rw [𝒜_apply, if_neg (by decide : (0 : Fin 3) ≠ 1)]
  simp only [v_zero, v_one, mul_one, zero_add, m, pow_one]
  calc
    ∑ r, q r * (-Real.sqrt 2 * t r)
        = ∑ r, -Real.sqrt 2 * (q r * t r) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring
    _ = -Real.sqrt 2 * ∑ r, q r * t r := (Finset.mul_sum _ _ _).symm
end BN
