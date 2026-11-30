-- Prove2me | Theorems.hex_36.hex_43.Thm_BN_Dinv_mulVec_v
-- name    : BN.Dinv_mulVec_v
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:00.982335+00:00
-- url     : https://prove2.me/theorems/364309a9-1a00-4b34-8465-d6a5c5c6486b
-- title:
--   BN: Dinv mul Vec v
-- statement:
--   The BN construction uses the Dinv mul Vec v property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L246-L251
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L246-L251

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

theorem BN.Dinv_mulVec_v (x tj : ℝ) :
    Dinv x *ᵥ v tj =
      ![1 - x ^ 2 * tj ^ 2, -Real.sqrt 2 * tj - Real.sqrt 2 * x * tj ^ 2, tj ^ 2] := by sorry
