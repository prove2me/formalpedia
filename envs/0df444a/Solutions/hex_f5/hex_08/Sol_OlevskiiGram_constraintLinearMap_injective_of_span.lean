-- Prove2me | solution 1 for OlevskiiGram.constraintLinearMap_injective_of_span
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:47:16.559541+00:00
-- url     : https://prove2.me/submissions/bb55feeb-4c5c-4fd8-8308-1ace60b38c4b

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
import Theorems.hex_3f.hex_ca.Thm_OlevskiiGram_realDot_self_eq_zero

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ)
    (hspan : Submodule.span ℝ (Set.range a) = ⊤) :
    Function.Injective (constraintLinearMap a) := by
  intro x y hxy
  suffices x - y = 0 by
    exact sub_eq_zero.mp this
  apply realDot_self_eq_zero.mp
  let φ : (n → ℝ) →ₗ[ℝ] ℝ := realDotLinearFunctional (x - y)
  have hmap : constraintLinearMap a (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hrange : Set.range a ⊆ φ.ker := by
    rintro v ⟨j, rfl⟩
    have hcoord := congrFun hmap j
    change realDot (x - y) (a j) = 0
    simpa [constraintLinearMap] using hcoord
  have hspan_le : Submodule.span ℝ (Set.range a) ≤ φ.ker :=
    (Submodule.span_le).2 hrange
  have hxmem : x - y ∈ φ.ker := by
    have htop_le : (⊤ : Submodule ℝ (n → ℝ)) ≤ φ.ker := by
      simpa [hspan] using hspan_le
    exact htop_le trivial
  exact hxmem
end OlevskiiGram
