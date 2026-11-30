-- Prove2me | Theorems.hex_0d.hex_76.Thm_OlevskiiGram_abs_add_endpointTimeBound_mul_eq_one
-- name    : OlevskiiGram.abs_add_endpointTimeBound_mul_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:19:23.769127+00:00
-- url     : https://prove2.me/theorems/0d76b7d0-88a8-52c4-b0e6-2b95a48a443d
-- title:
--   Olevskii Gram: abs add endpoint Time Bound mul eq one
-- statement:
--   At the scalar endpoint time, the scalar constraint is active.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L579-L586
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L579-L586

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

theorem OlevskiiGram.abs_add_endpointTimeBound_mul_eq_one {u v : ℝ} (hv : v ≠ 0) :
    |u + endpointTimeBound u v * v| = 1 := by sorry
