-- Prove2me | solution 1 for GlobalTheory.CarrierGap.offDiag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:01:48.030135+00:00
-- url     : https://prove2.me/submissions/3c11bb5c-b14a-47b5-87f9-61d097a7aa48

import Mathlib
import Definitions.hex_81.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremSConclusion
import Definitions.hex_7a.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierXVIndepP
import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_8e.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsCC
import Definitions.hex_88.hex_a9.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_MultiplicityOneUnitaryBranchingOfGapHyp
import Definitions.hex_d6.hex_41.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_DoubleCosetBesselBoundOfGapConstantLe
import Definitions.hex_7d.hex_6c.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_RealObjInInfinityXJsz
import Definitions.hex_92.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LinkSFinalP
import Definitions.hex_a9.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsFD
import Definitions.hex_97.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsGV
import Definitions.hex_83.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermRepUnram
import Definitions.hex_25.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KFinDenseMain
import Definitions.hex_7d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RhsWLimOfLeaves
import Definitions.hex_26.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CarrierNeedsFromD
import Definitions.hex_52.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OffK0Closed
import Theorems.hex_1a.hex_d7.Thm_GlobalTheory_CarrierGap_theoremS_leaves_of_carrierG
import Theorems.hex_dd.hex_28.Thm_GlobalTheory_CarrierGap_carrierP
import Theorems.hex_e1.hex_a7.Thm_CompanionTheory_Lime_BM_uniqGap_holds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0a.hex_dc.Thm_Formalism_L2_SG_Pf_SzHypFam_hA_of_ranks
import Theorems.hex_71.hex_a5.Thm_Formalism_L2_SG_Pf_SzHypFam_hRw_of_ranks
import Theorems.hex_c9.hex_ba.Thm_Formalism_L2_SG_Pf_SzHypFam_hTF_of_ranks
import Theorems.hex_2e.hex_ec.Thm_Formalism_L2_SG_Pf_SzHypOf_sizesRowS_of
import Theorems.hex_76.hex_da.Thm_Formalism_L2_SG_Pf_ThresholdLevels_thrRow_holds
import Theorems.hex_b2.hex_75.Thm_Formalism_L2_SG_Pf_finXC_of
import Theorems.hex_b9.hex_4e.Thm_Formalism_L2_SG_TheoremSConclusion_theoremS_of_conj
import Theorems.hex_26.hex_01.Thm_Formalism_L2_SG_ThmSOwn_absConvTied_holds
import Theorems.hex_2c.hex_26.Thm_Formalism_L2_SG_ThmSOwn_offDiagonalK0_of_rows
import Theorems.hex_02.hex_a6.Thm_Formalism_L2_SG_ThmSOwn_selOK_of
import Theorems.hex_5c.hex_9b.Thm_Formalism_L2_SG_ThmSOwn_theoremS_distinct_of_closed
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_af.hex_eb.Thm_P2M_CompanionTheory_Lime_BM_wuDecayOfGap_holds__2564b89370d7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.ThmSOwn
open GlobalTheory GlobalTheory.CarrierGap
namespace GlobalTheory.CarrierGap
theorem _root_.solution : PI.VolStabS.MassDataS.SWXS → Formalism.L2.SG.RowsPos.RowNGP → Formalism.L2.SG.RowsDef.RowsFinDim → ∀ (𝒞 : FamClass) (sel : SSel 𝒞), (∀ {eps : ℝ} (Fm : FamP eps) (hc : 𝒞 Fm) x (hx : Fm.x1 < x) (h0 : (sel Fm hc).1 ≤ x) (i : Fm.Ix x), Formalism.L2.SG.Pf.LocCP.LocTied (Fm.D x i)) → Formalism.L2.SG.Pf.SzHypFam.RanksRow 3 𝒞 → LoopRowS 3 𝒞 sel → Closed 𝒞 fun Fm _ => ∀ hc : 𝒞 Fm, TheoremSSelected Fm 3 (sel Fm hc) := by
  intro hSW hNG hRF 𝒞 sel hLoc hRk hLp
  have hWu : Formalism.L2.SG.Pf.WuDecayOfGap := CompanionTheory.Lime.BM.wuDecayOfGap_holds'
  have hTF := Formalism.L2.SG.Pf.SzHypFam.hTF_of_ranks 3 hRk
  have hOK := selOK_of 3 (Formalism.L2.SG.Pf.finXC_of hWu hRF) hWu sel hLoc hTF
  have hS : TheoremSDistinctWords := theoremS_distinct_of_closed (Formalism.L2.SG.TheoremSConclusion.theoremS_of_conj
    (theoremS_leaves_of_carrierG carrierP hNG hRF CompanionTheory.Lime.BM.uniqGap_holds hSW))
  exact offDiagonalK0_of_rows 3 hS (by norm_num) sel hOK
    (Formalism.L2.SG.Pf.SzHypOf.sizesRowS_of 3 sel (Formalism.L2.SG.Pf.SzHypFam.hRw_of_ranks 3 hRk)
      (Formalism.L2.SG.Pf.ThresholdLevels.thrRow_holds 3))
    (Formalism.L2.SG.Pf.SzHypFam.aSz 3) (Formalism.L2.SG.Pf.SzHypFam.hA_of_ranks 3 (by norm_num) hRk) hLp absConvTied_holds
end GlobalTheory.CarrierGap
