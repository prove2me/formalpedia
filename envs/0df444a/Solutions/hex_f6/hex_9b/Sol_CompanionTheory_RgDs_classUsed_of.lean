-- Prove2me | solution 1 for CompanionTheory.RgDs.classUsed_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:35:17.282298+00:00
-- url     : https://prove2.me/submissions/6e0d0de1-94b0-4cbf-b799-3f927328071d

import Definitions.hex_81.hex_47.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_Development
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_be.hex_b6.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsOfIsDSPar_d132f62b44ede5bc
import Definitions.hex_26.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConsequencesOfDsClass
import Definitions.hex_09.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasDiscreteSeriesKTypesOfHasParamCoverStatement
import Definitions.hex_c5.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CoverDiscreteSeriesUnitarilyEquivOfSameParamStatement
import Definitions.hex_b1.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HarishChandraModulesIndefiniteUnitaryGroupStatement
import Definitions.hex_48.hex_da.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_CoverExistsOf
import Theorems.hex_9b.hex_89.Thm_CompanionTheory_DiscreteSeriesGap_GapInv_dsUnique_dec
import Theorems.hex_49.hex_3b.Thm_CompanionTheory_DiscreteSeriesGap_GapInv_lowKMultOne_dec
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.RgDs
open Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.CoverDS GlobalTheory.Dec
namespace CompanionTheory.RgDs
theorem _root_.solution (hE : DSExists) (hK : KTypesAbove) (hI : DSInfChar) : ClassUsed := by
  intro n ε lam hl
  obtain ⟨G, _, _, π, hπ⟩ := hE n ε lam hl
  refine ⟨G, _, _, π, ⟨⟨hπ.1, hπ.2.1, hπ.2.2.1, hπ.2.2.2.1, hπ.2.2.2.2.1⟩, hI n ε lam G π hl hπ, ?_,
    hK n ε lam G π hl hπ⟩, fun H _ _ σ hσ => CompanionTheory.DiscreteSeriesGap.GapInv.dsUnique_dec n ε lam H σ G π hl hσ hπ⟩
  obtain ⟨S, hS⟩ := hπ.2.2.2.2.2.1
  exact ⟨S, hS, fun S' hS' => CompanionTheory.DiscreteSeriesGap.GapInv.lowKMultOne_dec n ε lam G π hl hπ S' S hS' hS⟩
end CompanionTheory.RgDs
