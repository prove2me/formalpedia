-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.coords_baseMap
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T19:44:37.012811+00:00
-- url     : https://prove2.me/submissions/f8d93172-2882-41d6-a004-443e36d15d81

import Mathlib
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AnisotropicRestrict
import Theorems.hex_ad.hex_f5.Thm_GroundTheory_Automorphic_Anisotropic_baseBasis_apply
import Theorems.hex_19.hex_75.Thm_GroundTheory_Automorphic_Anisotropic_rmatHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Anisotropic.rmatHom_apply

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Matrix TensorProduct
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K : Type*} [Field K] {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {A : Type*} [Ring A] [Algebra K A] (b : Module.Basis κ K A)
variable (R : Type*) [CommRing R] [Algebra K R]
variable {R} {R' : Type*} [CommRing R'] [Algebra K R']
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution (f : R →ₐ[K] R') (z : R ⊗[K] A) :
    coords b R' (baseMap f z) = f ∘ coords b R z := by
  have h : ∀ k, baseMap f (coords b R z k • baseBasis b R k) =
      f (coords b R z k) • baseBasis b R' k := by
    intro k
    simp only [baseBasis_apply, baseMap, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
  conv_lhs => rw [eq_sum_coords b R z]
  rw [map_sum, Finset.sum_congr rfl fun k _ => h k, map_sum]
  funext l
  rw [Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, coords_baseBasis, smul_eq_mul, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Function.comp_apply]
  rw [Finset.sum_ite_eq]
  simp
end GroundTheory.Automorphic.Anisotropic
