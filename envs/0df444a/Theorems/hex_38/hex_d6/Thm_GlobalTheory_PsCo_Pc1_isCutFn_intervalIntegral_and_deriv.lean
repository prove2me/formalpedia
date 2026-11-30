-- Prove2me | Theorems.hex_38.hex_d6.Thm_GlobalTheory_PsCo_Pc1_isCutFn_intervalIntegral_and_deriv
-- name    : GlobalTheory.PsCo.Pc1.isCutFn_intervalIntegral_and_deriv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:16:48.458432+00:00
-- url     : https://prove2.me/theorems/38d6b96f-eb48-56ee-89ef-4df61c43a003
-- title:
--   Pc1: is Cut Fn interval Integral and deriv
-- statement:
--   The Pc1 construction uses the is Cut Fn interval Integral and deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSmoothEventuallyZeroCutoffIntervalIntegralDeri.lean#L66-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSmoothEventuallyZeroCutoffIntervalIntegralDeri.lean#L66-L80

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
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc1

theorem GlobalTheory.PsCo.Pc1.isCutFn_intervalIntegral_and_deriv :
    ∀ (F : ℝ → ℝ → ℝ) (a b : ℝ), ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) →
      (∃ R : ℝ, ∀ s ∈ Set.uIcc a b, ∀ y, R ≤ y → F s y = 0) →
      GlobalTheory.PsCo.Pc1.IsCutFn (fun y => ∫ s in a..b, F s y) ∧
        ∀ y, deriv (fun y => ∫ s in a..b, F s y) y = ∫ s in a..b, deriv (F s) y := by sorry
