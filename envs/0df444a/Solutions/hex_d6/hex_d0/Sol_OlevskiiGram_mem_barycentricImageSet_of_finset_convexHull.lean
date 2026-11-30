-- Prove2me | solution 1 for OlevskiiGram.mem_barycentricImageSet_of_finset_convexHull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:03:07.016974+00:00
-- url     : https://prove2.me/submissions/35ccd6ad-55c8-4881-bd94-34bd311244f8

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
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {t : Finset E} {x : E}
    (hts : (t : Set E) ⊆ s) (hx : x ∈ convexHull ℝ (t : Set E)) :
    x ∈ barycentricImageSet s (Fintype.card t) := by
  classical
  rw [Finset.convexHull_eq] at hx
  rcases hx with ⟨w, hw_nonneg, hsum, hcenter⟩
  let e : t ≃ Fin (Fintype.card t) := Fintype.equivFin t
  refine ⟨fun r => w ((e.symm r : t) : E), fun r => ((e.symm r : t) : E), ?_, ?_, ?_⟩
  · have hsum_subtype : ∑ y : t, w (y : E) = 1 := by
      rw [← Finset.sum_attach t w] at hsum
      simpa using hsum
    constructor
    · intro r
      exact hw_nonneg ((e.symm r : t) : E) (e.symm r).property
    · rw [← hsum_subtype]
      symm
      simpa using Equiv.sum_comp e
        (fun r : Fin (Fintype.card t) => w ((e.symm r : t) : E))
  · intro r
    exact hts (e.symm r).property
  · have hcenter_sum : ∑ y : t, w (y : E) • (y : E) = x := by
      rw [Finset.centerMass_eq_of_sum_1 t id hsum] at hcenter
      rw [← Finset.sum_attach t (fun y => w y • id y)] at hcenter
      simpa using hcenter
    rw [← hcenter_sum]
    symm
    simpa using Equiv.sum_comp e
      (fun r : Fin (Fintype.card t) => w ((e.symm r : t) : E) • ((e.symm r : t) : E))
end OlevskiiGram
