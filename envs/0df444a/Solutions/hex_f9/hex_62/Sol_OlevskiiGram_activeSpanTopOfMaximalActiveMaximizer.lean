-- Prove2me | solution 1 for OlevskiiGram.activeSpanTopOfMaximalActiveMaximizer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:39:28.335149+00:00
-- url     : https://prove2.me/submissions/b25d12d4-6a19-4351-a924-561d95795e9b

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
import Theorems.hex_1c.hex_e9.Thm_OlevskiiGram_exists_nonzero_annihilating_activeSpan
import Theorems.hex_33.hex_b6.Thm_OlevskiiGram_activePerturbationContradiction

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
    activeConstraintSpan a x₀ = ⊤ := by
  intro hx₀max hx₀card
  by_contra hproper
  rcases exists_nonzero_annihilating_activeSpan a x₀ hproper with
    ⟨h, hhne, hhortho⟩
  exact activePerturbationContradiction a Φ hspan hconv x₀
    hx₀max hx₀card hproper h hhne hhortho
end OlevskiiGram
