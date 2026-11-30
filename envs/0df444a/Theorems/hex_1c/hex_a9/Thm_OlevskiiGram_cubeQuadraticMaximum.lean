-- Prove2me | Theorems.hex_1c.hex_a9.Thm_OlevskiiGram_cubeQuadraticMaximum
-- name    : OlevskiiGram.cubeQuadraticMaximum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:26:29.577589+00:00
-- url     : https://prove2.me/theorems/1ca9407a-5257-5155-b146-49fa0d61d188
-- title:
--   Olevskii Gram: cube Quadratic Maximum
-- statement:
--   The cube quadratic maximum follows from the support-function maximizer and the
--   real convex decomposition.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1593-L1624
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1593-L1624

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

theorem OlevskiiGram.cubeQuadraticMaximum
    {n : Type*} [Fintype n] [DecidableEq n]
    (A Apos : Matrix n n ℝ) :
    HasRealConvexDecomposition n →
    HasPositivePartSupportFunction A Apos →
      ∃ x : n → ℝ,
        InRealUnitCube x ∧ Apos.trace ≤ realQuadraticForm A x := by sorry
