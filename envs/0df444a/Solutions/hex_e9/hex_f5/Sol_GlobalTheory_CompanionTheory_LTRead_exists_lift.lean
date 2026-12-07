-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTRead.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:15:41.415961+00:00
-- url     : https://prove2.me/submissions/5a4963ad-f543-4d5d-8c07-ad753f8090e6

import Mathlib
import Definitions.hex_af.hex_9d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_LocalComparison_CoeTo1
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_2a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasPeriods
import Definitions.hex_c3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitDetEmbMat
import Definitions.hex_4f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankDdRFinsum
import Definitions.hex_2c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeRhamFilGradedSymbolToTateTwist
import Definitions.hex_b7.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConcretePeriodDeRhamModuleFinrankLe
import Definitions.hex_b2.hex_7f.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_TiedAInvOfTheta
import Definitions.hex_6f.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeRhamRankLubinTateLine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTRead
open Module TensorProduct GlobalTheory.CompanionTheory.DeRhamChar
namespace GlobalTheory.CompanionTheory.LTRead
theorem _root_.solution {F A B C : Type} [Field F] [Field A] [Field B] [Field C] [Algebra F A] [Algebra F B]
    [Algebra F C] [Algebra.IsAlgebraic F B] [IsAlgClosed C] (α : A →ₐ[F] B) (β : A →ₐ[F] C) :
    ∃ φ : B →ₐ[F] C, ∀ x, φ (α x) = β x := by
  let e : A ≃ₐ[F] α.fieldRange := AlgEquiv.ofInjectiveField α
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_adjoin_splits (F := F) (E := B) (K := C)
    (S := Set.univ) (fun s _ => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩)
    (β.comp e.symm.toAlgHom) (IntermediateField.adjoin_univ F B)
  refine ⟨φ, fun x => ?_⟩
  have h1 := DFunLike.congr_fun hφ (e x)
  calc φ (α x) = (φ.comp α.fieldRange.val) (e x) := rfl
    _ = (β.comp e.symm.toAlgHom) (e x) := h1
    _ = β (e.symm (e x)) := rfl
    _ = β x := by rw [e.symm_apply_apply]
end GlobalTheory.CompanionTheory.LTRead
