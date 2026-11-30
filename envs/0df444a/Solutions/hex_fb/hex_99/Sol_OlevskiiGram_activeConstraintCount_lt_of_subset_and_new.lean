-- Prove2me | solution 1 for OlevskiiGram.activeConstraintCount_lt_of_subset_and_new
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:44:55.323929+00:00
-- url     : https://prove2.me/submissions/cb99d92e-0bf8-4090-b199-e8248f85bc74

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
namespace OlevskiiGram
theorem _root_.solution
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (x y : n → ℝ)
    (hsubset : activeConstraintIndexSet a x ⊆ activeConstraintIndexSet a y)
    {jNew : ι}
    (hjOld : jNew ∉ activeConstraintIndexSet a x)
    (hjNew : jNew ∈ activeConstraintIndexSet a y) :
    activeConstraintCount a x < activeConstraintCount a y := by
  classical
  have hne : activeConstraintIndexSet a x ≠ activeConstraintIndexSet a y := by
    intro hxy
    exact hjOld (by simpa [hxy] using hjNew)
  have hssub :
      activeConstraintIndexSet a x ⊂ activeConstraintIndexSet a y :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, hne⟩
  simpa [activeConstraintCount] using Finset.card_lt_card hssub
end OlevskiiGram
