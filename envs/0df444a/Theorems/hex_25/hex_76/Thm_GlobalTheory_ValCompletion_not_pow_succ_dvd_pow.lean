-- Prove2me | Theorems.hex_25.hex_76.Thm_GlobalTheory_ValCompletion_not_pow_succ_dvd_pow
-- name    : GlobalTheory.ValCompletion.not_pow_succ_dvd_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T21:50:25.092806+00:00
-- url     : https://prove2.me/theorems/2576b890-ad9c-4283-be52-fd692ebc5ffb
-- title:
--   Val Completion: not pow succ dvd pow
-- statement:
--   The Val Completion construction uses the not pow succ dvd pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdicCompletionValuationRingCompleteValuationDoma.lean#L73-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdicCompletionValuationRingCompleteValuationDoma.lean#L73-L77

import Mathlib
import Definitions.hex_a7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdicCompletionValuationRingCompleteValuationDoma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory GlobalTheory.ValCompletion
variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V] {x : V}

theorem GlobalTheory.ValCompletion.not_pow_succ_dvd_pow (hx0 : x ≠ 0) (hxu : ¬ IsUnit x) (m : ℕ) : ¬ x ^ (m + 1) ∣ x ^ m := by sorry
