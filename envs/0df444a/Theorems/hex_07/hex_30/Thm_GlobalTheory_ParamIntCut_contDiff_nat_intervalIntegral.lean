-- Prove2me | Theorems.hex_07.hex_30.Thm_GlobalTheory_ParamIntCut_contDiff_nat_intervalIntegral
-- name    : GlobalTheory.ParamIntCut.contDiff_nat_intervalIntegral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:15:49.718751+00:00
-- url     : https://prove2.me/theorems/07301033-0c7a-5972-86bf-0f6a3a947a9d
-- title:
--   Param Int Cut: cont Diff nat interval Integral
-- statement:
--   The Param Int Cut construction uses the cont Diff nat interval Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSmoothEventuallyZeroCutoffIntervalIntegralDeri.lean#L42-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSmoothEventuallyZeroCutoffIntervalIntegralDeri.lean#L42-L60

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

theorem GlobalTheory.ParamIntCut.contDiff_nat_intervalIntegral (a b : ℝ) :
    ∀ (n : ℕ) (F : ℝ → ℝ → ℝ), ContDiff ℝ ∞ (Function.uncurry F) →
      ContDiff ℝ n (fun y => ∫ s in a..b, F s y)
  := by sorry
