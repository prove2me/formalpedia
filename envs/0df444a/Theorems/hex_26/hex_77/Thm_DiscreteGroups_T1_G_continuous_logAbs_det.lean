-- Prove2me | Theorems.hex_26.hex_77.Thm_DiscreteGroups_T1_G_continuous_logAbs_det
-- name    : DiscreteGroups.T1.G.continuous_logAbs_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:19:42.611796+00:00
-- url     : https://prove2.me/theorems/2677c396-eb52-55e8-a03e-58f999bc2118
-- title:
--   G: continuous log Abs det
-- statement:
--   The G construction uses the continuous log Abs det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/LogAbsEqLogIdeleNorm.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/LogAbsEqLogIdeleNorm.lean#L46-L52

import Definitions.hex_cb.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_PowerBoundFastDecay
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_fa.hex_e7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_LogAbsEqLogIdeleNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem DiscreteGroups.T1.G.continuous_logAbs_det : Continuous fun g : GA E n => logAbs g.val.det := by sorry
