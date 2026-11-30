-- Prove2me | Theorems.hex_2d.hex_16.Thm_PositivityTheory_RgBcC_RealD_injective_decomposition_action_of
-- name    : PositivityTheory.RgBcC.RealD.injective_decomposition_action_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:06:51.83314+00:00
-- url     : https://prove2.me/theorems/2d16b115-5cd2-5e5d-a47c-00138ba6059f
-- title:
--   Real D: injective decomposition action of
-- statement:
--   The Real D construction uses the injective decomposition action of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/InjectiveDecompositionAction.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/InjectiveDecompositionAction.lean#L79-L81

import Definitions.hex_e1.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_IsLevPairA
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD
variable {n : ℕ}

theorem PositivityTheory.RgBcC.RealD.injective_decomposition_action_of (hB : BdSqL) (hV : VanKL) (hR : BdSqL → VanKL → InjRL) (hU : InjRL → InjUU) (hH : HCdecL) (hA : ActUU) :
    InjectiveDecompositionAction := by sorry
