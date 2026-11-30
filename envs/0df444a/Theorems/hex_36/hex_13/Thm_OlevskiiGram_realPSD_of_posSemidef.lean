-- Prove2me | Theorems.hex_36.hex_13.Thm_OlevskiiGram_realPSD_of_posSemidef
-- name    : OlevskiiGram.realPSD_of_posSemidef
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:46:36.028846+00:00
-- url     : https://prove2.me/theorems/36138426-881a-5320-adaf-de3cb1e68071
-- title:
--   Olevskii Gram: real PSD of pos Semidef
-- statement:
--   Bridge from Mathlib's matrix PSD predicate to the scaffold's quadratic-form predicate.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1288-L1295
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1288-L1295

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

theorem OlevskiiGram.realPSD_of_posSemidef
    {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) :
    A.PosSemidef → RealPSD A := by sorry
