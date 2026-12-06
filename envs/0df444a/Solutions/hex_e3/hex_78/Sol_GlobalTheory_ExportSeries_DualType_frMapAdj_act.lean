-- Prove2me | solution 1 for GlobalTheory.ExportSeries.DualType.frMapAdj_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:47:21.672361+00:00
-- url     : https://prove2.me/submissions/ba9f8eae-8981-4c5f-b2cb-2760af9fb73b

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_14.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVectorLiftPairFlagLevelRealizedChain
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointHalfDatumStabilizerPairMove
import Definitions.hex_c7.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameMatrixMovedHomIntegralReductions
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_ae.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTwoDiagBlocksPropertiesStatement
import Definitions.hex_e0.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameTwistFamilySpecializationGoodStatement
import Definitions.hex_f0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacC
import Definitions.hex_45.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypeResidueCharsUnramifiedTupleStatement
import Definitions.hex_67.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionTrivialOffSupport
import Definitions.hex_99.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryDetCharacterEqProdResidueGoodBaseFrameStatement
import Definitions.hex_74.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypePlacesIsSplitNonconjugateOfAdmissible
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_25.hex_aa.Thm_GlobalTheory_AdjDatumMove_red_actO
import Theorems.hex_f6.hex_f3.Thm_GlobalTheory_InertVac_actO_inv_actO
import Theorems.hex_1d.hex_86.Thm_GlobalTheory_RatLattice_actO_inv_actO
import Theorems.hex_3b.hex_92.Thm_GlobalTheory_RatSubst_actO_inv_actO
import Theorems.hex_d0.hex_09.Thm_GlobalTheory_SplitHecke_actO_inv_actO
import Theorems.hex_7b.hex_f3.Thm_GlobalTheory_WeilVacMove_actO_inv_actO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links (PolF)
open Formalism.L2.NTheta (IsIdemAt)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.ExportSeries GlobalTheory.ExportSeries.DualType
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StepLaw (ResAt UnrOff)
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.ExportSeries.DualType
theorem _root_.solution (F : Frame S T) {g : GA D S} {h : GA D T} (sg : Lev.finE S g ∈ St F.βS) (sh : Lev.finE T h ∈ St F.βT) (x : WO S T) :
    (IsIntM (frMapAdj S T F.βS F.βT (actO S T g h x)) ↔ IsIntM (frMapAdj S T F.βS F.βT x)) ∧
      (IsIntM (frMapAdj S T F.βS F.βT x) → ∀ PP : Pl D.host.E, redM PP (frMapAdj S T F.βS F.βT (actO S T g h x)) =
        (redFn F.βS PP (Lev.finE S g)).val * redM PP (frMapAdj S T F.βS F.βT x) * ((redFn F.βT PP (Lev.finE T h))⁻¹).val) := by
  have sg' : Lev.finE S g⁻¹ ∈ St F.βS := by rw [map_inv]; exact inv_mem sg
  have sh' : Lev.finE T h⁻¹ ∈ St F.βT := by rw [map_inv]; exact inv_mem sh
  refine ⟨⟨fun hx => ?_, fun hx => (GlobalTheory.AdjDatumMove.red_actO S T _ _ sg sh hx).1⟩,
    fun hx PP => (GlobalTheory.AdjDatumMove.red_actO S T _ _ sg sh hx).2 PP⟩
  have := (GlobalTheory.AdjDatumMove.red_actO S T _ _ sg' sh' hx).1
  rwa [GlobalTheory.SplitHecke.actO_inv_actO] at this
end GlobalTheory.ExportSeries.DualType
