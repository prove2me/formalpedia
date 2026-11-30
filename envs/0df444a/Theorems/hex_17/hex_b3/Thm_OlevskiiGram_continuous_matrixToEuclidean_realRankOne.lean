-- Prove2me | Theorems.hex_17.hex_b3.Thm_OlevskiiGram_continuous_matrixToEuclidean_realRankOne
-- name    : OlevskiiGram.continuous_matrixToEuclidean_realRankOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:27:16.878559+00:00
-- url     : https://prove2.me/theorems/17b309fe-a7fc-58c6-aaee-e415782f823e
-- title:
--   Olevskii Gram: continuous matrix To Euclidean real Rank One
-- statement:
--   The rank-one flattening map is continuous on the real cube ambient space.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L968-L976
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L968-L976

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

theorem OlevskiiGram.continuous_matrixToEuclidean_realRankOne
    {d : Type*} [Fintype d] :
    Continuous (fun q : d → ℝ => matrixToEuclidean (realRankOne q)) := by sorry
