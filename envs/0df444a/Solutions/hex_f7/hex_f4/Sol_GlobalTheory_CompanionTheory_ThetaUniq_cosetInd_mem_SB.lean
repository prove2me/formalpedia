-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaUniq.cosetInd_mem_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:47.582486+00:00
-- url     : https://prove2.me/submissions/89196ba4-e376-450d-aaa3-aabba64a3110

import Mathlib
import Definitions.hex_26.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDualImports
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_07.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DenseHasCompactSupport
import Definitions.hex_4f.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDual
import Theorems.hex_38.hex_55.Thm_GlobalTheory_CompanionTheory_ThetaUniq_levelSub_isOpen
import Theorems.hex_0e.hex_69.Thm_GlobalTheory_CompanionTheory_ThetaUniq_levelSub_isCompact
import Theorems.hex_23.hex_a0.Thm_GlobalTheory_CompanionTheory_ThetaUniq_cosetInd_eq
import Theorems.hex_04.hex_15.Thm_GroundTheory_Automorphic_GJMatrix_cosetInd_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory Complex
open scoped Real TensorProduct Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaUniq
namespace GlobalTheory.CompanionTheory.ThetaUniq
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (N : ℕ), 0 < N → ∀ d : κ → F, cosetInd F N d ∈ SB (κ → FiniteAdeleRing (𝓞 F) F) := by
  intro F _ _ κ _ N hN d
  rw [cosetInd_eq]
  set c : κ → FiniteAdeleRing (𝓞 F) F := fun i => algebraMap F (FiniteAdeleRing (𝓞 F) F) (d i)
  have hop := levelSub_isOpen F κ hN
  have hS : IsClopen ((fun x => x - c) ⁻¹' (levelSub F κ N : Set (κ → FiniteAdeleRing (𝓞 F) F))) :=
    ⟨(AddSubgroup.isClosed_of_isOpen _ hop).preimage (continuous_id.sub continuous_const),
      hop.preimage (continuous_id.sub continuous_const)⟩
  have e : GroundTheory.Automorphic.GJMatrix.cosetInd (levelSub F κ N) c =
      ⇑(LocallyConstant.indicator (LocallyConstant.const _ (1 : ℂ)) hS) := by
    funext x
    rw [GroundTheory.Automorphic.GJMatrix.cosetInd_apply, LocallyConstant.indicator_apply_eq_if]
    exact if_congr Iff.rfl rfl rfl
  refine ⟨e ▸ LocallyConstant.isLocallyConstant _, ?_⟩
  have hK : IsCompact ((fun x => x - c) ⁻¹' (levelSub F κ N : Set (κ → FiniteAdeleRing (𝓞 F) F))) :=
    (Homeomorph.subRight c).isCompact_preimage.2 (levelSub_isCompact F κ N)
  refine HasCompactSupport.intro hK fun x hx => ?_
  rw [GroundTheory.Automorphic.GJMatrix.cosetInd_apply, if_neg (show ¬ (x - c ∈ levelSub F κ N) from hx)]
end GlobalTheory.CompanionTheory.ThetaUniq
