-- Prove2me | solution 1 for GlobalTheory.Chain.ItPairCompare.cast_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:02:29.058723+00:00
-- url     : https://prove2.me/submissions/92e614eb-16b6-4580-a2a2-5f3be46980ae

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_0d.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilSignShift
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_13.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParIffStepGap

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
theorem _root_.solution (a : Fin R.t) : (0 : ℚ) ≤ (a.1 : ℚ) ∧ (a.1 : ℚ) + 1 ≤ R.t :=
  ⟨by positivity, by exact_mod_cast a.2⟩
end GlobalTheory.Chain.ItPairCompare
