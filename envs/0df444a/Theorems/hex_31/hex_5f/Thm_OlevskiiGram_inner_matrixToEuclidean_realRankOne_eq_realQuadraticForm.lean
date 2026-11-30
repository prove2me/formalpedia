-- Prove2me | Theorems.hex_31.hex_5f.Thm_OlevskiiGram_inner_matrixToEuclidean_realRankOne_eq_realQuadraticForm
-- name    : OlevskiiGram.inner_matrixToEuclidean_realRankOne_eq_realQuadraticForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:43:21.691529+00:00
-- url     : https://prove2.me/theorems/315f362e-400a-50e7-94cf-9da7a4441622
-- title:
--   Olevskii Gram: inner matrix To Euclidean real Rank One eq real Quadratic Form
-- statement:
--   The flattened support value of a rank-one matrix is the quadratic form.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1233-L1246
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1233-L1246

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

theorem OlevskiiGram.inner_matrixToEuclidean_realRankOne_eq_realQuadraticForm
    {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) (q : d → ℝ) :
    inner ℝ (matrixToEuclidean A) (matrixToEuclidean (realRankOne q)) =
      realQuadraticForm A q := by sorry
