-- Prove2me | Theorems.hex_47.hex_5e.Thm_PositivityTheory_RgJS_completeHomogeneousGenerating_pi_hasSum
-- name    : PositivityTheory.RgJS.completeHomogeneousGenerating.pi_hasSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:34:04.412532+00:00
-- url     : https://prove2.me/theorems/475e82ad-b716-505e-a687-5168a39b9a10
-- title:
--   complete Homogeneous Generating: pi has Sum
-- statement:
--   The complete Homogeneous Generating construction uses the pi has Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/HGenerators/CompleteHomogeneousGenerating.lean#L22-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/HGenerators/CompleteHomogeneousGenerating.lean#L22-L50

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_2e.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_HGenerators_CompleteHomogeneousGenerating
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
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.completeHomogeneousGenerating

theorem PositivityTheory.RgJS.completeHomogeneousGenerating.pi_hasSum (m : ℕ) : ∀ (f : Fin m → ℕ → ℂ), (∀ i, Summable (fun n => ‖f i n‖)) →
    Summable (fun k : Fin m → ℕ => ‖∏ i, f i (k i)‖) ∧ HasSum (fun k : Fin m → ℕ => ∏ i, f i (k i)) (∏ i, ∑' n, f i n) := by sorry
