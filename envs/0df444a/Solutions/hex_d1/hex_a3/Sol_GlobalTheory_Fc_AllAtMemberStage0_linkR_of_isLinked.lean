-- Prove2me | solution 1 for GlobalTheory.Fc.AllAtMemberStage0.linkR_of_isLinked
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T08:34:44.001596+00:00
-- url     : https://prove2.me/submissions/1f10c858-d362-4465-b0d6-e228c87e3b8a

import Mathlib
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Definitions.hex_94.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GeometricWeakTiesOfStrong
import Definitions.hex_a8.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeServiceGlobalReciprocityStatement
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowAAtGAtBuilt
import Definitions.hex_96.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DivisionSecondComplementConstructedPoints
import Definitions.hex_82.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowJOnOfRowHPA
import Definitions.hex_e6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodEntriesAtBuiltStatement
import Definitions.hex_5e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassCountBoundParamsLambdaConstructedPoints
import Definitions.hex_fc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowHInstROfHU
import Definitions.hex_04.hex_71.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LPrjSurjAt
import Definitions.hex_f0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TupAllUsedAtPart
import Definitions.hex_de.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHyperplaneVolumeRatioSiegelWeil
import Definitions.hex_1d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AtChoice
import Definitions.hex_fd.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowCountsOfLabels
import Definitions.hex_47.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowHTwOfTie
import Definitions.hex_da.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowRepresentationBasePosition
import Definitions.hex_d6.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LinkedBundlesOfCasselmanWallach
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.RT GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.AllAtMemberStage0
namespace GlobalTheory.Fc.AllAtMemberStage0
theorem _root_.solution {hL : GlobalTheory.Published.LocalLanglandsGL} (p : Prm hL) (K : Ctx) (β : BPt K) (c : ℝ) (b : Bundle β.D β.O c)
    (h : IsLinked p K β c b) : LinkR p K β c b.R := by
  obtain ⟨q, b', ⟨w⟩, e⟩ := h
  refine ⟨q, b'.R, w.recPin, ?_⟩
  exact congrArg (fun t : Σ (D : D7) (O : Obj D), Bundle D O c => (⟨t.1, t.2.1, t.2.2.R⟩ : Σ (D : D7) (O : Obj D), BdRec D O c)) e
end GlobalTheory.Fc.AllAtMemberStage0
