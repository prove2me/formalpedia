-- Prove2me | Theorems.hex_0d.hex_c1.Thm_OlevskiiGram_constraintPolytope_isClosed
-- name    : OlevskiiGram.constraintPolytope_isClosed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:03:22.625991+00:00
-- url     : https://prove2.me/theorems/0dc149cf-dbc7-5456-838f-b65484e9d9e5
-- title:
--   Olevskii Gram: constraint Polytope is Closed
-- statement:
--   The constraint polytope is closed.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L335-L341
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L335-L341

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

theorem OlevskiiGram.constraintPolytope_isClosed {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) :
    IsClosed (constraintPolytope a) := by sorry
