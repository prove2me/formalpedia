-- Prove2me | Theorems.hex_01.hex_8b.Thm_GlobalTheory_sum_valsQ_of_invariant
-- name    : GlobalTheory.sum_valsQ_of_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:22:39.742683+00:00
-- url     : https://prove2.me/theorems/018b0d9f-93a4-5366-8248-8119ef414f56
-- title:
--   Global Theory: sum vals Q of invariant
-- statement:
--   The Global Theory construction uses the sum vals Q of invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SumValsQOfInvariant.lean#L19-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SumValsQOfInvariant.lean#L19-L51

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_06.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumRangeMulOfPeriodic
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumValsQOfInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
open GlobalTheory

theorem GlobalTheory.sum_valsQ_of_invariant (E : Type) [Field E] [NumberField E]
    (P : HeightOneSpectrum (𝓞 E)) (K : Type) [Field K] (f : E → K) (B₀ : ℕ)
    (hf : ∀ a u, IntAt P u → f (a + (qOf P : E) ^ B₀ * u) = f a) (A B : ℕ) (hB : B₀ ≤ B) :
    ∑ a ∈ LocE.valsQ E (qOf P) A B, f a
      = (qOf P : K) ^ (B - B₀) * ∑ a ∈ LocE.valsQ E (qOf P) A B₀, f a := by sorry
