-- Prove2me | Theorems.hex_33.hex_b3.Thm_OlevskiiGram_trace_posPart_eq_sum_posPart_eigenvalues
-- name    : OlevskiiGram.trace_posPart_eq_sum_posPart_eigenvalues
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:50:09.482404+00:00
-- url     : https://prove2.me/theorems/33b3402c-ff7f-583a-a20f-fe8104485b9c
-- title:
--   Olevskii Gram: trace pos Part eq sum pos Part eigenvalues
-- statement:
--   Trace of the CFC positive part as the sum of positive eigenvalue parts.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1332-L1337
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1332-L1337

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

theorem OlevskiiGram.trace_posPart_eq_sum_posPart_eigenvalues
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.IsHermitian) :
    (A⁺).trace = ∑ i, (hA.eigenvalues i)⁺ := by sorry
