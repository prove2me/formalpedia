-- Prove2me | Theorems.hex_20.hex_9a.Thm_GlobalTheory_KummerCob_divisor_descends
-- name    : GlobalTheory.KummerCob.divisor_descends
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T23:02:44.529394+00:00
-- url     : https://prove2.me/theorems/209ad36c-a3a4-5ebd-b11a-ad5d922d2ad9
-- title:
--   Kummer Cob: divisor descends
-- statement:
--   The Kummer Cob construction uses the divisor descends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerDivisorDescendsFunctionField.lean#L92-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerDivisorDescendsFunctionField.lean#L92-L135

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_e5.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZetaMemRange
import Definitions.hex_3d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerExtensionPrimeNotMapComapLeSqStatement
import Definitions.hex_a8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DivisorDescentModUnramifiedGaloisSubmoduleStatement
import Definitions.hex_e1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationEqOneOfPowEqSpanStatement
import Definitions.hex_8f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassGroupAffineCurveDivisibleCharZeroStatement
import Definitions.hex_77.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerDivisorDescendsFunctionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open GlobalTheory GlobalTheory.KummerCob

theorem GlobalTheory.KummerCob.divisor_descends : ∀ (k K Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k[X] K] [Algebra (RatFunc k) K]
    [IsScalarTower k[X] (RatFunc k) K] [FiniteDimensional (RatFunc k) K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (N : ℕ) (ζ : Ω), 0 < N → IsPrimitiveRoot ζ N →
    ∀ (a b : K) (α β : Ω), a ∈ FunctionField.ringOfIntegers k K → a⁻¹ ∈ FunctionField.ringOfIntegers k K →
      b ∈ FunctionField.ringOfIntegers k K → b⁻¹ ∈ FunctionField.ringOfIntegers k K → a ≠ 0 → b ≠ 0 →
      α ^ N = algebraMap K Ω a → β ^ N = algebraMap K Ω b →
      ∀ θ : Ω, θ ≠ 0 → θ ^ N ∈ IntermediateField.adjoin K {α, β} →
      (∀ s : Ω ≃ₐ[K] Ω, ∃ u ∈ IntermediateField.adjoin K {α, β}, u ≠ 0 ∧ s (θ ^ N) = θ ^ N * u ^ N) →
      ∃ f : K, f ≠ 0 ∧ ∀ B : ValuationSubring Ω, GlobalTheory.NeedB.Over (FunctionField.ringOfIntegers k K).toSubring B →
        ∃ c ∈ IntermediateField.adjoin K {α, β}, c ≠ 0 ∧ B.valuation (θ ^ N / (algebraMap K Ω f * c ^ N)) = 1 := by sorry
