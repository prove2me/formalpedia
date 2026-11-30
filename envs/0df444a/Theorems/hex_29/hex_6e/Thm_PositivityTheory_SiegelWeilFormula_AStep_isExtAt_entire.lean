-- Prove2me | Theorems.hex_29.hex_6e.Thm_PositivityTheory_SiegelWeilFormula_AStep_isExtAt_entire
-- name    : PositivityTheory.SiegelWeilFormula.AStep.isExtAt_entire
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:32:08.936664+00:00
-- url     : https://prove2.me/theorems/296e7b0c-7efc-561c-a34d-ccfbf1195896
-- title:
--   AStep: is Ext At entire
-- statement:
--   The AStep construction uses the is Ext At entire property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicDilations/IsExtAtOfDiff.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicDilations/IsExtAtOfDiff.lean#L56-L57

import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Definitions.hex_85.hex_89.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_IsExtAtOfDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology GlobalTheory.Cont
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.AStep

theorem PositivityTheory.SiegelWeilFormula.AStep.isExtAt_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (s₀ : ℂ) : IsExtAt f s₀ f := by sorry
