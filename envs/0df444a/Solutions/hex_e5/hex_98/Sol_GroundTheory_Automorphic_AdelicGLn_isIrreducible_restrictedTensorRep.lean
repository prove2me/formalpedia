-- Prove2me | solution 1 for GroundTheory.Automorphic.AdelicGLn.isIrreducible_restrictedTensorRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:00:34.374197+00:00
-- url     : https://prove2.me/submissions/1cb0c95c-46af-4b30-9e6c-721c292e21aa

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_1d.hex_c8.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Existence
import Definitions.hex_cf.hex_61.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Uniqueness
import Definitions.hex_2f.hex_8e.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GeneralLinearIntegers
import Theorems.hex_5e.hex_f4.Thm_GroundTheory_Automorphic_RestrictedTensor_isIrreducible_comp
import Theorems.hex_a6.hex_64.Thm_GroundTheory_Automorphic_AdelicGLn_finrank_fixedVectors_integralGL_le_one
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_2d.hex_b3.Thm_GroundTheory_Automorphic_RestrictedTensor_isIrreducible_restrictedTensorRep
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
open Filter Function Module Set NumberField IsDedekindDomain
open scoped _root_.RestrictedProduct
open GroundTheory.Automorphic.AdelicGLn
open RestrictedTensor
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
variable {W : HeightOneSpectrum (𝓞 K) → Type*} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
  {π : ∀ v, Representation ℂ (GL (Fin n) (v.adicCompletion K)) (W v)} {ξ : ∀ v, W v}
namespace GroundTheory.Automorphic.AdelicGLn
theorem _root_.solution (hπ : ∀ v, IsAdmissible (π v))
    (hirr : ∀ v, (π v).IsIrreducible)
    (hξ : ∀ᶠ v in cofinite, ξ v ∈ fixedVectors (π v) (GLnLocal.integralGL (v.adicCompletion K) n))
    (hξ0 : ∀ᶠ v in cofinite, ξ v ≠ 0) :
    (adelicTensorRep π ξ hξ).IsIrreducible := by
  refine isIrreducible_comp (RestrictedTensor.isIrreducible_restrictedTensorRep hπ hirr hξ hξ0 ?_)
    (fun y => ⟨(finiteRestrictedEquiv K n).symm y, (finiteRestrictedEquiv K n).apply_symm_apply y⟩)
  filter_upwards [hξ, hξ0] with v h1 h2 u hu
  have : FiniteDimensional ℂ (fixedVectors (π v) (GLnLocal.integralGL (v.adicCompletion K) n)) :=
    (hπ v).2 _ (GLnLocal.isCompact_integralGL _ n) (GLnLocal.isOpen_integralGL _ n)
  have hle := finrank_fixedVectors_integralGL_le_one n (hπ v).1 (hirr v)
  have hspan : Submodule.span ℂ {ξ v} =
      fixedVectors (π v) (GLnLocal.integralGL (v.adicCompletion K) n) :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 h1)
      (hle.trans (by rw [finrank_span_singleton h2]))
  rw [← hspan, Submodule.mem_span_singleton] at hu
  obtain ⟨c, rfl⟩ := hu
  exact ⟨c, rfl⟩
end GroundTheory.Automorphic.AdelicGLn
