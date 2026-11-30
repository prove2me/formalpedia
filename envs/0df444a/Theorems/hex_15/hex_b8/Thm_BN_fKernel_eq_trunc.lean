-- Prove2me | Theorems.hex_15.hex_b8.Thm_BN_fKernel_eq_trunc
-- name    : BN.fKernel_eq_trunc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:53.813015+00:00
-- url     : https://prove2.me/theorems/15b86c21-eb7d-4912-9fb1-70a5667e0c59
-- title:
--   BN: f Kernel eq trunc
-- statement:
--   The BN construction uses the f Kernel eq trunc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L232-L244
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L232-L244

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

theorem BN.fKernel_eq_trunc (ti x : ℝ) :
    fKernel x ti = 2 * ti * x - x ^ 2 + truncSq ti x := by sorry
