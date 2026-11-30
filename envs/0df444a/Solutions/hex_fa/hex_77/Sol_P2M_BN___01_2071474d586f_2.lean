-- Prove2me | solution 2 for P2M_BN___01_2071474d586f
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:22:24.440306+00:00
-- url     : https://prove2.me/submissions/a0e1a449-4687-4642-860a-5032bd178396

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic


set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
theorem _root_.solution : 𝒜 t q 0 1 = -Real.sqrt 2 * m t q 1  := by
  have e : ∀ a b : Fin 3, 𝒜 t q a b = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b + ∑ i, q i * (v (t i) a * v (t i) b) := fun a b => by
    simp [𝒜, Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [e]
  simp only [v, m, Finset.mul_sum, pow_one, Matrix.one_apply, Fin.isValue]
  simp
  exact Finset.sum_congr rfl fun i _ => by ring



