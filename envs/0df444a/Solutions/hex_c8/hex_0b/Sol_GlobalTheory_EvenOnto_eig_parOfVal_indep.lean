-- Prove2me | solution 1 for GlobalTheory.EvenOnto.eig_parOfVal_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:34:05.847733+00:00
-- url     : https://prove2.me/submissions/131ccf40-7a13-4d43-9f99-73141850ed52

import Mathlib
import Definitions.hex_16.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ChainParSucc
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TransferOn
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_aa.hex_82.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_EisRegularAtOfEisPoleLE
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_a9.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LinearIndependentOfIsParamFunV
import Definitions.hex_ad.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspMultiplicitySpaceSpanSphericalEigenPartsEqToStatement
import Definitions.hex_8a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvenRankChainEigenPartHasParametersStatement
import Definitions.hex_e0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspMultiplicityMemSphericalEigenPartOfValueParaStatement
import Definitions.hex_9d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvenThetaChainSpannedParamsOfValueIndependent
import Theorems.hex_e2.hex_a6.Thm_GlobalTheory_EvenOnto_parIndep_even
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_8d.hex_30.Thm_GlobalTheory_T_cuspMultiplicitySpace_span_sphericalEigenParts_eq_top
import Theorems.hex_a4.hex_9e.Thm_GlobalTheory_T_cuspMultiplicity_mem_sphericalEigenPart_of_value_params
import Theorems.hex_2f.hex_d1.Thm_GlobalTheory_T_evenRankChain_eigenPart_has_parameters


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.EvenOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.EvenOnto
namespace GlobalTheory.EvenOnto
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecay → ∀ D : D7, FinDim D → MetEx D → EigSpan D ∧ ParOfVal D ∧ ParIndep D := by
  intro hC D hF hM
  refine ⟨?_, ?_, parIndep_even D⟩
  · intro c hc j hj s hs
    have hspan := GlobalTheory.T.cuspMultiplicitySpace_span_sphericalEigenParts_eq_top hC D hF c hc j hj s hs
    have hpar := GlobalTheory.T.evenRankChain_eigenPart_has_parameters hC D c hc j hj s hs
    rw [eq_top_iff, ← hspan]
    refine Submodule.span_le.2 ?_
    rintro u ⟨e, he⟩
    by_cases h0 : u = 0
    · rw [h0]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ((hpar u e he).1 h0)
  · intro c hc j hj s hs x w B hv hf
    obtain ⟨e, he⟩ := GlobalTheory.T.cuspMultiplicity_mem_sphericalEigenPart_of_value_params hC D hM c hc j hj s hs x w B hv hf
    exact (GlobalTheory.T.evenRankChain_eigenPart_has_parameters hC D c hc j hj s hs x e he).2 w B hv hf
end GlobalTheory.EvenOnto
