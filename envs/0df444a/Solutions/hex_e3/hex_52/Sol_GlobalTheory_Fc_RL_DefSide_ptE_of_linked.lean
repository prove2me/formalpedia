-- Prove2me | solution 1 for GlobalTheory.Fc.RL.DefSide.ptE_of_linked
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T07:28:44.399691+00:00
-- url     : https://prove2.me/submissions/f691ee06-5ad5-402f-8c35-6141b886cebd

import Mathlib
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_81.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelColumnsFromTiesStatement
import Definitions.hex_27.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelCompatibilitiesStandardKernelDataTrueColumStatement
import Definitions.hex_30.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerSizesOfStdKer
import Definitions.hex_ae.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamRowsSizes
import Definitions.hex_f4.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSymmetricColumnFormsStepZeroFiniteCharacteStatement
import Definitions.hex_0b.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalLinkOfBranchIdentitiesAndMultiplicity
import Definitions.hex_5b.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_LogXLowerFamilyOfTheorems
import Definitions.hex_f7.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_HeckeRamifiedZeroAll
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
import Definitions.hex_5a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeilUnitaryEntries
import Theorems.hex_f7.hex_e6.Thm_GlobalTheory_Fc_RL_DefSide_ptE_of_wit
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.RT GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.RL GlobalTheory.Fc.RL.DefSide
namespace GlobalTheory.Fc.RL.DefSide
theorem _root_.solution {hL : GlobalTheory.Published.LocalLanglandsGL} {p : Prm hL} {K : Ctx} (β : BPt K) (c : ℝ) (b : Bundle β.D β.O c)
    (h : IsLinked p K β c b) : PtE _ _ c b := by
  obtain ⟨q, b', ⟨w⟩, e⟩ := h
  exact Eq.mpr (congrArg (fun y : Σ (D : D7) (O : Obj D), Bundle D O c => PtE y.1 y.2.1 c y.2.2) e) (ptE_of_wit q b' w)
end GlobalTheory.Fc.RL.DefSide
