-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviTensor.evMap_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:54:02.852735+00:00
-- url     : https://prove2.me/submissions/d5034fc2-9b9f-4410-bfbb-d22979e97ffb

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAdmissibleDecomposableCompEquiv
import Definitions.hex_53.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContractsTensorProductChain
import Definitions.hex_a7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivProdChosenIrrGLPairDegreeZero
import Definitions.hex_29.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicInductionFiniteLength
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_e7.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleOfFiniteLengthSubquotients
import Definitions.hex_be.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalOfSmIndFixed
import Definitions.hex_67.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIrreducibleOfFixed
import Definitions.hex_bd.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfSumApplyEqZero
import Definitions.hex_4a.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviIrreducibleTensorDecomposition
import Theorems.hex_38.hex_a2.Thm_GlobalTheory_CompanionTheory_LeviTensor_eq_top_of_stable
import Theorems.hex_ff.hex_6c.Thm_GlobalTheory_CompanionTheory_LeviTensor_evMap_equivariant
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a0.hex_64.Thm_GlobalTheory_CompanionTheory_EvalTensor_lift_flip_subtype_injective
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviTensor
variable {G H V X : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
namespace GlobalTheory.CompanionTheory.LeviTensor
theorem _root_.solution {ρ : Representation ℂ (G × H) V} {σ : Representation ℂ G X}
    (hi : ρ.IsIrreducible) (hσ : σ.IsIrreducible)
    (hS : ∀ A : X →ₗ[ℂ] X, (∀ g s, A (σ g s) = σ g (A s)) → ∃ c : ℂ, A = c • LinearMap.id)
    {i : X →ₗ[ℂ] V} (hm : i ∈ homSp ρ σ) (h0 : i ≠ 0) : Function.Bijective (evMap ρ σ) := by
  refine ⟨GlobalTheory.CompanionTheory.EvalTensor.lift_flip_subtype_injective σ (ρ.comp (MonoidHom.inl G H)) hσ hS (homSp ρ σ) (fun f hf g s => hf g s), ?_⟩
  have hT := eq_top_of_stable hi (LinearMap.range (evMap ρ σ)) (by
      rintro p _ ⟨x, rfl⟩
      exact ⟨_, evMap_equivariant ρ σ p x⟩) (fun hb => by
      obtain ⟨s, hs⟩ : ∃ s, i s ≠ 0 := by
        by_contra! h
        exact h0 (LinearMap.ext h)
      have h1 : i s ∈ LinearMap.range (evMap ρ σ) := ⟨s ⊗ₜ ⟨i, hm⟩, rfl⟩
      rw [hb, Submodule.mem_bot] at h1
      exact hs h1)
  exact LinearMap.range_eq_top.1 hT
end GlobalTheory.CompanionTheory.LeviTensor
