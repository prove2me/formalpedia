-- Prove2me | solution 1 for OlevskiiGram.matrixL2Operator_one_sub_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:07:25.98837+00:00
-- url     : https://prove2.me/submissions/8b56caea-52a5-40e9-89c5-9c45b59ea652

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Definitions.hex_df.hex_83.Def_Lean_Code_ComplexReduction

set_option autoImplicit true
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℂ) :
    matrixL2Operator (1 - A) (WithLp.toLp 2 x) =
      WithLp.toLp 2 x - matrixL2Operator A (WithLp.toLp 2 x) := by
  simp [matrixL2Operator, sub_eq_add_neg]
end OlevskiiGram
