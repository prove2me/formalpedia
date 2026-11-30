-- Prove2me | Theorems.hex_02.hex_67.Thm_BN_IsTotallyNonneg_mul_diagonal
-- name    : BN.IsTotallyNonneg.mul_diagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:34:26.807136+00:00
-- url     : https://prove2.me/theorems/0267b71b-af62-5c27-b6e4-d3019888bcbf
-- title:
--   Is Totally Nonneg: mul diagonal
-- statement:
--   The Is Totally Nonneg construction uses the mul diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L325-L335
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L325-L335

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
set_option autoImplicit true
open BN
open Function Matrix Set
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem BN.IsTotallyNonneg.mul_diagonal {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι κ ℝ}
    (hA : IsTotallyNonneg A) {d : κ → ℝ} (hd : ∀ j, 0 ≤ d j) :
    IsTotallyNonneg (A * diagonal d) := by sorry
