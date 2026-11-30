-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.idealV_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:40:33.44914+00:00
-- url     : https://prove2.me/submissions/d42fb8ef-d68f-443a-b69e-7b17a7117640

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_55.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistApply
import Definitions.hex_96.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactFirstTermBundle
import Definitions.hex_da.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LinearIndependentMapVec
import Definitions.hex_e6.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitAction
import Definitions.hex_30.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FilteredExactSequenceProjectorBundlesStatement
import Definitions.hex_90.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModuleBasisLatticeBundleFreeStatement
import Definitions.hex_40.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgebraActionBundleFiltrationStepStatement
import Definitions.hex_34.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealDescendingOneDimQuotientStatement
import Definitions.hex_53.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SplitHermitianGeneratorsExist
import Theorems.hex_b7.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_act_tmul
import Theorems.hex_34.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_chiT_tmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
open GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
theorem _root_.solution (K k O V : Type) [Field K] [Field k] [Algebra k K] [CommRing O]
    [AddCommGroup V] [Module K V] (ρ : O →+* Module.End K V) (χ : O →+* k) :
    idealV (act k ρ) (RingHom.ker (chiT χ)) =
      ⨆ a : O, LinearMap.range (ρ a - algebraMap k K (χ a) • LinearMap.id) := by
  set W := ⨆ a : O, LinearMap.range (ρ a - algebraMap k K (χ a) • LinearMap.id) with hW
  have hmem : ∀ (a : O) (v : V), ρ a v - algebraMap k K (χ a) • v ∈ W := fun a v =>
    Submodule.mem_iSup_of_mem a ⟨v, by simp⟩
  have h : ∀ (x : TensorProduct ℤ k O) (v : V),
      act k ρ x v - algebraMap k K (chiT χ x) • v ∈ W := by
    intro x v
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c a =>
      rw [act_tmul, chiT_tmul, map_mul, mul_smul, LinearMap.smul_apply, ← smul_sub]
      exact Submodule.smul_mem _ _ (hmem a v)
    | add u w hu hw =>
      have := add_mem hu hw
      simp only [map_add, LinearMap.add_apply, add_smul]
      convert this using 1
      abel
  refine le_antisymm (iSup_le fun a => ?_) (iSup_le fun a => ?_)
  · rintro _ ⟨v, rfl⟩
    have h0 : chiT χ (a : TensorProduct ℤ k O) = 0 := a.2
    simpa [h0] using h a v
  · rintro _ ⟨v, rfl⟩
    have ht : (1 : k) ⊗ₜ[ℤ] a - (χ a) ⊗ₜ[ℤ] (1 : O) ∈ RingHom.ker (chiT χ) := by
      rw [RingHom.mem_ker, map_sub, chiT_tmul, chiT_tmul]; simp
    refine Submodule.mem_iSup_of_mem ⟨_, ht⟩ ⟨v, ?_⟩
    simp [act_tmul]
end GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
