-- Prove2me | solution 2 for OlevskiiGram.continuous_weightedSquareSum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:32:49.749246+00:00
-- url     : https://prove2.me/submissions/b5a11b50-fce7-4b42-90ba-8ae00cc84ee5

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
theorem solution
    {n : Type*} [Fintype n] (c : n → ℝ) :
    Continuous (weightedSquareSum c) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold weightedSquareSum; first | fun_prop | continuity | measurability | simp_all | aesop)
