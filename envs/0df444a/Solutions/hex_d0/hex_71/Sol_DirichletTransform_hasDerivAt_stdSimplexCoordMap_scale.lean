-- Prove2me | solution 1 for DirichletTransform.hasDerivAt_stdSimplexCoordMap_scale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:35:40.895375+00:00
-- url     : https://prove2.me/submissions/b7c36e12-6c75-4cb8-8d33-8000a8329dc6

module
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
public import Theorems.hex_63.hex_a0.Thm_DirichletTransform_sum_stdSimplexTangentVector
public import Theorems.hex_52.hex_1e.Thm_DirichletTransform_stdSimplexTangentVector_self
public import Theorems.hex_9e.hex_1b.Thm_DirichletTransform_stdSimplexCoordMap_face_apply_self
public import Theorems.hex_c1.hex_4c.Thm_DirichletTransform_stdSimplexCoordMap_scale_eq_line
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff


attribute [local simp] DirichletTransform.sum_stdSimplexTangentVector
attribute [local simp] DirichletTransform.stdSimplexTangentVector_self
attribute [local simp] DirichletTransform.stdSimplexCoordMap_face_apply_self

set_option autoImplicit true
@[expose] public section
open Complex Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (i : ι) (t : ℝ)
    {v : {j : ι // j ≠ i} → ℝ} (hv : ∑ j, v j = 1) :
    HasDerivAt (fun s : ℝ => stdSimplexCoordMap i (fun j => (1 - s) * v j))
      (Pi.single i (1 : ℝ) - stdSimplexCoordMap i v) t := by
  have heq :
      (fun s : ℝ => stdSimplexCoordMap i (fun j => (1 - s) * v j)) =
        fun s => (s : ℝ) • Pi.single i (1 : ℝ) + (1 - s) • stdSimplexCoordMap i v :=
    funext fun s => stdSimplexCoordMap_scale_eq_line i s hv
  rw [heq]
  have hid : HasDerivAt (fun s : ℝ => s) (1 : ℝ) t := hasDerivAt_id t
  have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1) t := by
    simpa using hid.const_sub (1 : ℝ)
  have hderiv :
      (1 : ℝ) • Pi.single i (1 : ℝ) + (-1 : ℝ) • stdSimplexCoordMap i v =
        Pi.single i (1 : ℝ) - stdSimplexCoordMap i v := by
    simp [one_smul, neg_one_smul, sub_eq_add_neg]
  rw [← hderiv]
  exact (hid.smul_const _).add (h1.smul_const _)
end DirichletTransform
