-- Prove2me | Theorems.hex_25.hex_6d.Thm_GlobalTheory_SquareImageInterval_image_sq_Ioi
-- name    : GlobalTheory.SquareImageInterval.image_sq_Ioi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:43:46.837006+00:00
-- url     : https://prove2.me/theorems/256dc03b-2eed-4789-83b2-487ec27a1ee2
-- title:
--   Square Image Interval: image sq Ioi
-- statement:
--   The Square Image Interval construction uses the image sq Ioi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ImageSqIoi.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ImageSqIoi.lean#L7-L13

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

theorem GlobalTheory.SquareImageInterval.image_sq_Ioi : (fun r : ℝ => r ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by sorry
