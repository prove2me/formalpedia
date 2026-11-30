-- Prove2me | Theorems.hex_0d.hex_5d.Thm_PositivityTheory_SiegelWeilFormula_AStep_iterDerivPow
-- name    : PositivityTheory.SiegelWeilFormula.AStep.iterDerivPow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:32:06.961958+00:00
-- url     : https://prove2.me/theorems/0d5de132-3331-58b0-b887-54490316beb2
-- title:
--   AStep: iter Deriv Pow
-- statement:
--   The AStep construction uses the iter Deriv Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicDilations/IsExtAtOfDiff.lean#L9-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicDilations/IsExtAtOfDiff.lean#L9-L34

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

theorem PositivityTheory.SiegelWeilFormula.AStep.iterDerivPow (k : ℕ) : ∀ (f g : ℂ → ℂ) (s₀ : ℂ), AnalyticAt ℂ g s₀ → (f =ᶠ[𝓝 s₀] fun z => (z - s₀) ^ k * g z) →
    (∀ i < k, iteratedDeriv i f s₀ = 0) ∧ iteratedDeriv k f s₀ = (k.factorial : ℂ) * g s₀ := by sorry
