-- Prove2me | solution 1 for CompanionTheory.Pf1.SegRepC.MultOne.isSmooth_piTensor_segTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:20:40.348703+00:00
-- url     : https://prove2.me/submissions/1fddd3fd-2c13-4b21-a97c-2f888e4dc527

import Mathlib
import Definitions.hex_cf.hex_75.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_SegTwo
import Definitions.hex_ff.hex_fd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetMultiplicityPosOfSocle
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_03.hex_5a.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_MultOne
import Theorems.hex_41.hex_53.Thm_CompanionTheory_Pf1_SegRepC_MultOne_isSmooth_segTerm
import Theorems.hex_bb.hex_5e.Thm_GlobalTheory_SmGL_isSmooth_piTensor
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult GlobalTheory.Published GlobalTheory.SegmentRepModel
open CompanionTheory CompanionTheory.Pf1 CompanionTheory.Pf1.SegRepC CompanionTheory.Pf1.SegRepC.MultOne
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace CompanionTheory.Pf1.SegRepC.MultOne
theorem _root_.solution {d l : ℕ} (σ : IrrRep (GL (Fin d) k)) :
    IsSmooth (piTensor (segTerm σ.ρ l)) :=
  isSmooth_piTensor fun a => isSmooth_segTerm σ a
end CompanionTheory.Pf1.SegRepC.MultOne
