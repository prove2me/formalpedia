-- Prove2me | Theorems.hex_2f.hex_4d.Thm_PositivityTheory_ThKEst_RealFourierCoefficientBounds_shift_smooth
-- name    : PositivityTheory.ThKEst.RealFourierCoefficientBounds.shift_smooth
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T05:53:04.035582+00:00
-- url     : https://prove2.me/theorems/2f4dbec0-d5ab-460d-b926-ac376babbdaf
-- title:
--   Real Fourier Coefficient Bounds: shift smooth
-- statement:
--   The Real Fourier Coefficient Bounds construction uses the shift smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/CoefRealA.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/CoefRealA.lean#L25-L26

import Mathlib
import Definitions.hex_f8.hex_fb.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefRealA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst PositivityTheory.ThKEst.RealFourierCoefficientBounds
open MeasureTheory SchwartzMap
open scoped FourierTransform ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem PositivityTheory.ThKEst.RealFourierCoefficientBounds.shift_smooth (f : SchwartzMap V ℂ) (x : V) : ContDiff ℝ ∞ fun u => f (u + x) := by sorry
