-- Prove2me | Theorems.hex_3f.hex_ca.Thm_OlevskiiGram_realDot_self_eq_zero
-- name    : OlevskiiGram.realDot_self_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:29:49.285817+00:00
-- url     : https://prove2.me/theorems/3fcafe87-99c9-5d4a-b76d-0d64739bb4cf
-- title:
--   Olevskii Gram: real Dot self eq zero
-- statement:
--   A vector with zero dot product against itself is zero.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L125-L133
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L125-L133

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

theorem OlevskiiGram.realDot_self_eq_zero {ι : Type*} [Fintype ι] {x : ι → ℝ} :
    realDot x x = 0 ↔ x = 0 := by sorry
