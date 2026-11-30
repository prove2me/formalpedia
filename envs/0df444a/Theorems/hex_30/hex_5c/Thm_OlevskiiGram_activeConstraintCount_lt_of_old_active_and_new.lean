-- Prove2me | Theorems.hex_30.hex_5c.Thm_OlevskiiGram_activeConstraintCount_lt_of_old_active_and_new
-- name    : OlevskiiGram.activeConstraintCount_lt_of_old_active_and_new
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:54:47.614693+00:00
-- url     : https://prove2.me/theorems/305c6eeb-018f-4862-b7d8-a0a1c5de0d90
-- title:
--   Olevskii Gram: active Constraint Count lt of old active and new
-- statement:
--   If all old active constraints remain active and one inactive constraint becomes
--   active, then the active count strictly increases.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L74-L89
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L74-L89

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

theorem OlevskiiGram.activeConstraintCount_lt_of_old_active_and_new
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (x y : n → ℝ) {jNew : ι}
    (hold : ∀ j, |realDot x (a j)| = 1 → |realDot y (a j)| = 1)
    (hjOldInactive : |realDot x (a jNew)| ≠ 1)
    (hjNewActive : |realDot y (a jNew)| = 1) :
    activeConstraintCount a x < activeConstraintCount a y := by sorry
