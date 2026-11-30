-- Prove2me | solution 1 for BN.dotProduct_mulVec_vecMulVec_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:39.736658+00:00
-- url     : https://prove2.me/submissions/293aa9b6-a6d4-4e9f-813a-83b26c41d4af

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Theorems.hex_0d.hex_f1.Thm_BN_mulVec_vecMulVec_self

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
namespace BN
theorem _root_.solution (w x : Fin 3 → ℝ) :
    x ⬝ᵥ vecMulVec w w *ᵥ x = (w ⬝ᵥ x) ^ 2 := by
  rw [mulVec_vecMulVec_self, dotProduct_smul, smul_eq_mul, dotProduct_comm x, ← sq]
end BN
