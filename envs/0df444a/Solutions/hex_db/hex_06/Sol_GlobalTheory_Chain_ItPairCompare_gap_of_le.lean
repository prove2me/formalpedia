-- Prove2me | solution 1 for GlobalTheory.Chain.ItPairCompare.gap_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:55:15.428415+00:00
-- url     : https://prove2.me/submissions/06905b48-4e9f-4c42-aa5e-0e150e0c56da

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_0d.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilSignShift
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_13.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParIffStepGap
import Theorems.hex_cd.hex_31.Thm_GlobalTheory_Chain_ItPairCompare_gap_of_lt
import Theorems.hex_d1.hex_47.Thm_Formalism_L2_Col_RowPar_gap_be


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.IndefiniteRowSideFullHecke.WeilSignShift (NcGapGt NcGapGe minSig shiftPar alV alW lamS lamT StepGap StepWeil VacVec fockOf)
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.ItPairCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Ranks} (P : HCParam R)
namespace GlobalTheory.Chain.ItPairCompare
theorem _root_.solution {i j : Fin R.m} (h : i.1 ≤ j.1) : ((R.t : ℚ) + 3) / 2 ≤ P.e j - P.b i := by
  have ht : (0 : ℚ) ≤ R.t := by positivity
  rcases h.eq_or_lt with h | h
  · rw [Fin.ext h]; exact P.gap_be j
  · have := gap_of_lt P h; have := P.gap_be i; have := P.gap_be j; linarith
end GlobalTheory.Chain.ItPairCompare
