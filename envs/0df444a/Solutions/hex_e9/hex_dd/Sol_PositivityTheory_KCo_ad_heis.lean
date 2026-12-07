-- Prove2me | solution 1 for PositivityTheory.KCo.ad_heis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:10:20.138003+00:00
-- url     : https://prove2.me/submissions/7c9babe4-a12f-49d7-8cb4-17941a34be77

import Definitions.hex_f5.hex_e8.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictDef
import Definitions.hex_ca.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ActEEqOfConjRelated
import Definitions.hex_79.hex_ab.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_HermitianCharacters_SelfDualLatticeFiltrationCharacter
import Definitions.hex_4c.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_WeilRepresentationThetaEquivariance
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_ec.hex_d0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictAd
import Theorems.hex_b9.hex_35.Thm_PositivityTheory_KCo_schr_inst
import Theorems.hex_f4.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_SvN_indep_of
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_7e.hex_1b.Thm_PositivityTheory_Member_ZakTransform_at_iff
import Theorems.hex_5f.hex_ae.Thm_PositivityTheory_Member_ZakTransform_offP_eq
import Theorems.hex_47.hex_1e.Thm_PositivityTheory_Member_ZakTransform_schr_tens
import Theorems.hex_97.hex_8f.Thm_PositivityTheory_Member_ZakTransform_schr_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open PositivityTheory.Member.ZakTransform GlobalTheory.CompanionTheory.Ar.SvN GlobalTheory.EmbChart
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {v : Pl F}
namespace PositivityTheory.KCo
theorem _root_.solution (ψ : AddChar (AF F) ℂ) (w : (κ → AF F) × (κ → AF F)) (hw : At (evFin F v) w) (φ : (κ → Fv F v) → ℂ) :
    Acts (evFin F v) (schr ψ w) φ (@schr _ _ (invTwo v) (psiV ψ v) κ _ (locW v w) φ) := by
  intro r hr
  rw [schr_inst, schr_tens ψ _ _ (indep_of hr.1), offP_eq, sub_smul, (at_iff _).1 hw, one_smul, sub_self, schr_zero]
  rfl
end PositivityTheory.KCo
