-- Prove2me | solution 1 for isClosed_stdSimplexAffineSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:17.645829+00:00
-- url     : https://prove2.me/submissions/b639209c-6014-4d86-9599-9ae5f6cd9c88

module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Definitions.hex_83.hex_fe.Def_StdSimplexMeasure_Coordinates
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
variable {R : Type*}
open scoped Classical
open Convexity
theorem _root_.solution :
    IsClosed (stdSimplexAffineSet (R := ℝ) (ι := ι)) := by
  have heq : stdSimplexAffineSet (R := ℝ) (ι := ι) =
      (fun x : ι → ℝ ↦ ∑ i, x i) ⁻¹' {1} := by
    ext x
    change x ∈ fintypeAffineCoords ι ℝ ↔ _
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_fintypeAffineCoords_iff_sum]
  rw [heq]
  exact isClosed_singleton.preimage
    (continuous_finsetSum _ (fun i _ ↦ continuous_apply i))
