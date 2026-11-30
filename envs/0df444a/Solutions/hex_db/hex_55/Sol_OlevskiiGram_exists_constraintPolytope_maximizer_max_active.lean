-- Prove2me | solution 1 for OlevskiiGram.exists_constraintPolytope_maximizer_max_active
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:14:22.796656+00:00
-- url     : https://prove2.me/submissions/556312c4-b163-4384-9447-4f18cfabab00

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
import Theorems.hex_27.hex_1b.Thm_OlevskiiGram_exists_constraintPolytope_maximizer
import Theorems.hex_0a.hex_9e.Thm_OlevskiiGram_activeConstraintCount_le_card

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (Φ : (n → ℝ) → ℝ)
    (hspan : Submodule.span ℝ (Set.range a) = ⊤)
    (hcont : Continuous Φ) :
    ∃ x₀ : n → ℝ,
      IsConstraintPolytopeMaximizer a Φ x₀ ∧
      ∀ x : n → ℝ,
        IsConstraintPolytopeMaximizer a Φ x →
          activeConstraintCount a x ≤ activeConstraintCount a x₀ := by
  classical
  rcases exists_constraintPolytope_maximizer a Φ hspan hcont with
    ⟨x, hxmem, hxmax⟩
  let P : ℕ → Prop := fun k =>
    ∃ x : n → ℝ, IsConstraintPolytopeMaximizer a Φ x ∧ activeConstraintCount a x = k
  have hP : P (activeConstraintCount a x) :=
    ⟨x, ⟨hxmem, hxmax⟩, rfl⟩
  have hbound : activeConstraintCount a x ≤ Fintype.card ι :=
    activeConstraintCount_le_card a x
  let k₀ := Nat.findGreatest P (Fintype.card ι)
  have hk₀P : P k₀ := Nat.findGreatest_spec (P := P) hbound hP
  rcases hk₀P with ⟨x₀, hx₀max, hx₀card⟩
  refine ⟨x₀, hx₀max, ?_⟩
  intro y hymax
  have hyP : P (activeConstraintCount a y) := ⟨y, hymax, rfl⟩
  have hybound : activeConstraintCount a y ≤ Fintype.card ι :=
    activeConstraintCount_le_card a y
  have hle : activeConstraintCount a y ≤ k₀ :=
    Nat.le_findGreatest (P := P) hybound hyP
  rwa [hx₀card]
end OlevskiiGram
