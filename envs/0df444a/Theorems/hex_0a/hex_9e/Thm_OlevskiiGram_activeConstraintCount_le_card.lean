-- Prove2me | Theorems.hex_0a.hex_9e.Thm_OlevskiiGram_activeConstraintCount_le_card
-- name    : OlevskiiGram.activeConstraintCount_le_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:11:13.189217+00:00
-- url     : https://prove2.me/theorems/0a9e63bd-3ccb-4c82-87f2-1763defd21a1
-- title:
--   Olevskii Gram: active Constraint Count le card
-- statement:
--   The number of active constraints is bounded by the total number of constraints.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L391-L402
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L391-L402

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

theorem OlevskiiGram.activeConstraintCount_le_card
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (x : n → ℝ) :
    activeConstraintCount a x ≤ Fintype.card ι := by sorry
