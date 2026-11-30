-- Prove2me | Theorems.hex_26.hex_7e.Thm_GlobalTheory_RootIdeal_exists_count_spanSingleton_eq_mul
-- name    : GlobalTheory.RootIdeal.exists_count_spanSingleton_eq_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:01:47.880158+00:00
-- url     : https://prove2.me/theorems/267eae49-b4e1-5536-ba36-7b54e0097cd3
-- title:
--   Root Ideal: exists count span Singleton eq mul
-- statement:
--   The Root Ideal construction uses the exists count span Singleton eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCountSpanSingletonEqMul.lean#L32-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCountSpanSingletonEqMul.lean#L32-L68

import Mathlib
import Definitions.hex_79.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCountSpanSingletonEqMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.RootIdeal

theorem GlobalTheory.RootIdeal.exists_count_spanSingleton_eq_mul (K : Type) [Field K] [NumberField K]
    (r : HeightOneSpectrum (𝓞 K) →₀ ℚ) :
    ∃ (n : ℕ) (x : K), 0 < n ∧ x ≠ 0 ∧ ∀ v : HeightOneSpectrum (𝓞 K),
      ((FractionalIdeal.count K v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) x) : ℤ) : ℚ) = n * r v := by sorry
