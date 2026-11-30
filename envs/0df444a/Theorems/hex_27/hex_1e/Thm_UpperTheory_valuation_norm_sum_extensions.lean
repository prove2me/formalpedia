-- Prove2me | Theorems.hex_27.hex_1e.Thm_UpperTheory_valuation_norm_sum_extensions
-- name    : UpperTheory.valuation_norm_sum_extensions
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:48:09.103845+00:00
-- url     : https://prove2.me/theorems/271e2063-1aab-4832-98cf-4358086a66af
-- title:
--   Upper Theory: valuation norm sum extensions
-- statement:
--   The Upper Theory construction uses the valuation norm sum extensions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ValuationNormSumExtensions.lean#L126-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ValuationNormSumExtensions.lean#L126-L152

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OrdFracEqValuationInvOfIsLocalization
import Definitions.hex_73.hex_54.Def_Development_AutomorphicArithmetic_DivisorFrames_ValuationNormSumExtensions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing NumberField IsDedekindDomain GlobalTheory.ValCount
open scoped Classical

theorem UpperTheory.valuation_norm_sum_extensions :
    ∀ (K L : Type) [Field K] [Field L] [CharZero K] (φ : K →+* L), φ.Finite → ∀ (W : ValuationSubring K) [IsDiscreteValuationRing W], {V : ValuationSubring L | V.comap φ = W}.Finite ∧ (∀ V : ValuationSubring L, V.comap φ = W → IsDiscreteValuationRing V) ∧ ∀ x : L, x ≠ 0 → vord W (rnorm φ x) = ∑ᶠ V : ValuationSubring L, if V.comap φ = W then vord V x * (vdeg φ V : ℤ) else 0 := by sorry
