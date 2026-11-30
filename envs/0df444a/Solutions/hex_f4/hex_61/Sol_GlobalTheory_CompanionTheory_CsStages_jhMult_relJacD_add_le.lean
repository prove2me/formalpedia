-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CsStages.jhMult_relJacD_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:38:22.79994+00:00
-- url     : https://prove2.me/submissions/97e27038-4d64-46df-a7db-bf991fb9fe73

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_a9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientOfEquiv
import Definitions.hex_68.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetModuleInStagesRefinedBlocks
import Definitions.hex_ca.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelativeJacquetPiExteriorTensorEquivNormalized
import Definitions.hex_a9.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientRelativeJacquetBlockLevi
import Definitions.hex_86.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PiExteriorTensorFlattenedIndexEquivNested
import Definitions.hex_88.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicModulusSqrtCharRefinedBlocksInStages
import Definitions.hex_d3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinSigmaFinEquivSymmStrictMonoToLex
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityJacquetEqBorelJacquetOfS
import Definitions.hex_18.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JhMultMulLeOfSteps
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_e1.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityTransitiveLe
import Theorems.hex_d3.hex_9b.Thm_GlobalTheory_CompanionTheory_CsStages_jhMult_add_le
import Theorems.hex_b1.hex_27.Thm_GlobalTheory_JacStagesExact_relJacMap_injective
import Theorems.hex_d1.hex_b3.Thm_GlobalTheory_JacStagesExact_relJacMap_surjective
import Theorems.hex_37.hex_81.Thm_GlobalTheory_LocGL_HasSupport_isSmooth
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos GlobalTheory.JacStages
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CsStages
open GlobalTheory.JacStagesExact
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {s : ℕ} {d t : Fin s → ℕ} {d' : ∀ a, Fin (t a) → ℕ} (e' : ∀ a, (Σ b, Fin (d' a b)) ≃ Fin (d a))
  {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
namespace GlobalTheory.CompanionTheory.CsStages
theorem _root_.solution {ρ : Representation ℂ (Levi k fun a => Fin (d a)) W} (hρ : IsSmooth ρ)
    {S T : Subrepresentation ρ} (h : T ≤ S) (τ : Representation ℂ (∀ a, Levi k fun b => Fin (d' a b)) U) :
    jhMult τ (relJacD e' T.toRepresentation) + jhMult τ (relJacD e' (subQuot S T)) ≤
      jhMult τ (relJacD e' S.toRepresentation) := by
  let ι : T.toRepresentation.IntertwiningMap S.toRepresentation :=
    ⟨Submodule.inclusion h, fun _ => rfl⟩
  let p : S.toRepresentation.IntertwiningMap (subQuot S T) := ⟨Submodule.mkQ _, fun _ => rfl⟩
  have hS : IsSmooth S.toRepresentation :=
    (IsSubquotient.of_injective (⟨S.toSubmodule.subtype, fun _ => rfl⟩ :
      S.toRepresentation.IntertwiningMap ρ) Subtype.val_injective).isSmooth hρ
  refine jhMult_add_le (relJacMap e' ι) (relJacMap e' p)
    (relJacMap_injective e' hS ι (Submodule.inclusion_injective h))
    (relJacMap_surjective e' p (Submodule.Quotient.mk_surjective _)) fun x => ?_
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  show Submodule.Quotient.mk (p (ι u)) = 0
  have : p (ι u) = 0 := (Submodule.Quotient.mk_eq_zero _).2 u.2
  rw [this]
  rfl
end GlobalTheory.CompanionTheory.CsStages
