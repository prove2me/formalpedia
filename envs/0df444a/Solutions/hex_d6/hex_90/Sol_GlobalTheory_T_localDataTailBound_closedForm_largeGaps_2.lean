-- Prove2me | solution 2 for GlobalTheory.T.localDataTailBound_closedForm_largeGaps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:23:02.463951+00:00
-- url     : https://prove2.me/submissions/ed12807e-a1dd-4854-bedc-cda16e813e4d

import Mathlib
import Definitions.hex_4a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalDataTailBoundClosedFormLargeGaps
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MomAllP
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_f0.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalDataTailBoundClosedFormLargeGapsStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_47.hex_87.Thm_GlobalTheory_TypeAsm_TailTopGap_tailP_of_gap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp GlobalTheory.TypeAsm Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.GapIn.Hyp → TailP := by
  first | exact @GlobalTheory.TypeAsm.TailTopGap.tailP_of_gap | exact GlobalTheory.TypeAsm.TailTopGap.tailP_of_gap | (intros; apply GlobalTheory.TypeAsm.TailTopGap.tailP_of_gap <;> assumption)
end _root_.GlobalTheory.T
