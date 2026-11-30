-- Prove2me | solution 1 for OlevskiiGram.continuous_weightedSquareSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:26:35.315743+00:00
-- url     : https://prove2.me/submissions/5dc2f972-dd8e-4e3c-9fe6-298f89c45529

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n : Type*} [Fintype n] (c : n → ℝ) :
    Continuous (weightedSquareSum c) := by
  unfold weightedSquareSum
  fun_prop
end OlevskiiGram
