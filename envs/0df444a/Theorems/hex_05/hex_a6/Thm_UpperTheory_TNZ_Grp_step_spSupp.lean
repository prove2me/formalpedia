-- Prove2me | Theorems.hex_05.hex_a6.Thm_UpperTheory_TNZ_Grp_step_spSupp
-- name    : UpperTheory.TNZ.Grp.step_spSupp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T12:09:19.055198+00:00
-- url     : https://prove2.me/theorems/05a63a19-6c39-53f7-a1b5-392e0ecf5409
-- title:
--   Grp: step sp Supp
-- statement:
--   The Grp construction uses the step sp Supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpSupp.lean#L99-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpSupp.lean#L99-L156

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_94.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientUnramPrinSeriesOfHasSupport
import Definitions.hex_62.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionTensorProductHasFiniteLength
import Definitions.hex_96.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchurAdmissibleAlt
import Definitions.hex_28.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCovBySubmodule
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_fc.hex_72.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpSupp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory.TNZ.Grp
open P_spSupp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : ℕ}

theorem UpperTheory.TNZ.Grp.step_spSupp (G : Grp k n) : G.SpecialSupportProp := by sorry
