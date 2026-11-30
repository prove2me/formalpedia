-- Prove2me | solution 1 for OlevskiiGram.isCompact_barycentricImageSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:00:28.47067+00:00
-- url     : https://prove2.me/submissions/6bfdf288-cc42-4854-b98b-c3eff5c36a1a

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
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : IsCompact s) (k : ℕ) :
    IsCompact (barycentricImageSet s k) := by
  let D : Set ((Fin k → ℝ) × (Fin k → E)) :=
    {x | x.1 ∈ stdSimplex ℝ (Fin k) ∧ ∀ i, x.2 i ∈ s}
  have hD : IsCompact D := by
    have hw : IsCompact (stdSimplex ℝ (Fin k)) := isCompact_stdSimplex ℝ (Fin k)
    have hz : IsCompact {z : Fin k → E | ∀ i, z i ∈ s} :=
      isCompact_pi_infinite (fun _ => hs)
    have hprod := hw.prod hz
    convert hprod using 1
    ext x
    rfl
  let F : ((Fin k → ℝ) × (Fin k → E)) → E := fun x => ∑ i, x.1 i • x.2 i
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  have himage : F '' D = barycentricImageSet s k := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.1, y.2, hy.1, hy.2, rfl⟩
    · rintro ⟨w, z, hw, hz, hx⟩
      exact ⟨(w, z), ⟨hw, hz⟩, hx⟩
  rw [← himage]
  exact hD.image hF
end OlevskiiGram
