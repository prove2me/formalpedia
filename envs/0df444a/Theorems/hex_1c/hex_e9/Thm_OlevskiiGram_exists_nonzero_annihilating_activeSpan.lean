-- Prove2me | Theorems.hex_1c.hex_e9.Thm_OlevskiiGram_exists_nonzero_annihilating_activeSpan
-- name    : OlevskiiGram.exists_nonzero_annihilating_activeSpan
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:01:52.460409+00:00
-- url     : https://prove2.me/theorems/1ce9287b-815b-562e-8f0d-b4caca5f885c
-- title:
--   Olevskii Gram: exists nonzero annihilating active Span
-- statement:
--   If the active span is proper, there is a nonzero direction annihilating every
--   active constraint vector under `realDot`.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L212-L227
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L212-L227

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

theorem OlevskiiGram.exists_nonzero_annihilating_activeSpan
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (x : n → ℝ)
    (hproper : activeConstraintSpan a x ≠ ⊤) :
    ∃ h : n → ℝ,
      h ≠ 0 ∧ ∀ j, |realDot x (a j)| = 1 → realDot h (a j) = 0 := by sorry
