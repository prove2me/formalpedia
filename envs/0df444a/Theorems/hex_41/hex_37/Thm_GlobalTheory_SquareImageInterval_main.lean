-- Prove2me | Theorems.hex_41.hex_37.Thm_GlobalTheory_SquareImageInterval_main
-- name    : GlobalTheory.SquareImageInterval.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:01:20.010645+00:00
-- url     : https://prove2.me/theorems/4137d112-2786-59f3-becc-f29b2ca7838c
-- title:
--   Square Image Interval: main
-- statement:
--   The Square Image Interval construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ImageSqIoi.lean#L15-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ImageSqIoi.lean#L15-L40

import Mathlib
import Definitions.hex_a9.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ImageSqIoi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SquareImageInterval
open MeasureTheory

theorem GlobalTheory.SquareImageInterval.main : ∀ (G : ℝ → ENNReal), ∫⁻ (r : ℝ) in Set.Ioi (0 : ℝ), ENNReal.ofReal r * G r
    = ∫⁻ (u : ℝ) in Set.Ioi (0 : ℝ), (2 : ENNReal)⁻¹ * G √u := by sorry
