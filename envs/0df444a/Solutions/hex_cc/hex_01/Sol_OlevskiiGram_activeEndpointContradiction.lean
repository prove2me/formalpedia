-- Prove2me | solution 1 for OlevskiiGram.activeEndpointContradiction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:16:56.043079+00:00
-- url     : https://prove2.me/submissions/1ddb42c9-08d7-4aa4-9ce2-a40480cf42a5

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
import Theorems.hex_1a.hex_ee.Thm_OlevskiiGram_endpoints_are_maximizers_of_convex_combination
import Theorems.hex_6c.hex_28.Thm_OlevskiiGram_activeEndpointWithMoreActiveConstraints

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (Φ : (n → ℝ) → ℝ)
    (hspan : Submodule.span ℝ (Set.range a) = ⊤)
    (hconv : ConvexOn ℝ (constraintPolytope a) Φ)
    (x₀ : n → ℝ) :
    IsConstraintPolytopeMaximizer a Φ x₀ →
    (∀ x : n → ℝ,
      IsConstraintPolytopeMaximizer a Φ x →
        activeConstraintCount a x ≤ activeConstraintCount a x₀) →
    activeConstraintSpan a x₀ ≠ ⊤ →
    (h : n → ℝ) →
    h ≠ 0 →
    (∀ j, |realDot x₀ (a j)| = 1 → realDot h (a j) = 0) →
    (δ : ℝ) →
    0 < δ →
    (∀ t : ℝ, |t| ≤ δ → x₀ + t • h ∈ constraintPolytope a) →
    False := by
  intro hx₀max hx₀card hproper h hhne hhortho δ hδpos hlocal
  rcases activeEndpointWithMoreActiveConstraints a hspan x₀
      hproper h hhne hhortho δ hδpos hlocal with
    ⟨xPlus, xMinus, c, d, hxPlus, hxMinus, hc, hd, hcd, hcomb, hcount_lt⟩
  have hxPlusMax :
      IsConstraintPolytopeMaximizer a Φ xPlus :=
    (endpoints_are_maximizers_of_convex_combination a Φ hconv hx₀max
      hxPlus hxMinus hc hd hcd hcomb).1
  exact (not_lt_of_ge (hx₀card xPlus hxPlusMax)) hcount_lt
end OlevskiiGram
