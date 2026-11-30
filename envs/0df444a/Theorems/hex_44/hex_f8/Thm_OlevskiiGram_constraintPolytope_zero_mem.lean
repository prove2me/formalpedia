-- Prove2me | Theorems.hex_44.hex_f8.Thm_OlevskiiGram_constraintPolytope_zero_mem
-- name    : OlevskiiGram.constraintPolytope_zero_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:03:20.198623+00:00
-- url     : https://prove2.me/theorems/44f82667-540d-5179-8fa2-e4e808211e0e
-- title:
--   Olevskii Gram: constraint Polytope zero mem
-- statement:
--   The constraint polytope always contains the origin.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L328-L332
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L328-L332

import Definitions.hex_a5.hex_c1.Def_Lean_Code_Definitions
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram

theorem OlevskiiGram.constraintPolytope_zero_mem {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) :
    (0 : n → ℝ) ∈ constraintPolytope a := by sorry
