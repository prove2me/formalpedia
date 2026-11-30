-- Prove2me | Theorems.hex_0d.hex_3e.Thm_GlobalTheory_ParamIntCut_hasDerivAt_snd
-- name    : GlobalTheory.ParamIntCut.hasDerivAt_snd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:15:48.800012+00:00
-- url     : https://prove2.me/theorems/0d3ee0fd-dc33-4729-86f6-f303a6ce4a0e
-- title:
--   Param Int Cut: has Deriv At snd
-- statement:
--   The Param Int Cut construction uses the has Deriv At snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSmoothEventuallyZeroCutoffIntervalIntegralDeri.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSmoothEventuallyZeroCutoffIntervalIntegralDeri.lean#L10-L16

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

theorem GlobalTheory.ParamIntCut.hasDerivAt_snd {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ 1 (Function.uncurry F)) (s y : ℝ) :
    HasDerivAt (F s) (fderiv ℝ (Function.uncurry F) (s, y) (0, 1)) y := by sorry
