-- Prove2me | Theorems.hex_05.hex_12.Thm_GlobalTheory_ParamIntCut_hasDerivAt_intervalIntegral
-- name    : GlobalTheory.ParamIntCut.hasDerivAt_intervalIntegral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:15:20.115163+00:00
-- url     : https://prove2.me/theorems/05120c64-699f-5c3f-badb-7ab275084d2e
-- title:
--   Param Int Cut: has Deriv At interval Integral
-- statement:
--   The Param Int Cut construction uses the has Deriv At interval Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSmoothEventuallyZeroCutoffIntervalIntegralDeri.lean#L18-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSmoothEventuallyZeroCutoffIntervalIntegralDeri.lean#L18-L40

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_24.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothEventuallyZeroCutoffIntervalIntegralDeri
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set MeasureTheory
open GlobalTheory GlobalTheory.ParamIntCut

theorem GlobalTheory.ParamIntCut.hasDerivAt_intervalIntegral {F : ℝ → ℝ → ℝ} (a b : ℝ)
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (y₀ : ℝ) :
    HasDerivAt (fun y => ∫ s in a..b, F s y)
      (∫ s in a..b, fderiv ℝ (Function.uncurry F) (s, y₀) (0, 1)) y₀ := by sorry
