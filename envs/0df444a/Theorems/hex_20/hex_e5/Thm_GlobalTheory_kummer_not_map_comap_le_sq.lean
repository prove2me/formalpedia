-- Prove2me | Theorems.hex_20.hex_e5.Thm_GlobalTheory_kummer_not_map_comap_le_sq
-- name    : GlobalTheory.kummer_not_map_comap_le_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:31:57.857229+00:00
-- url     : https://prove2.me/theorems/20e531e2-d39b-55e5-9e37-b02848e2264e
-- title:
--   Global Theory: kummer not map comap le sq
-- statement:
--   The Global Theory construction uses the kummer not map comap le sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerExtensionPrimeNotMapComapLeSq.lean#L164-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerExtensionPrimeNotMapComapLeSq.lean#L164-L208

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_19.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerExtensionPrimeNotMapComapLeSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open GlobalTheory

theorem GlobalTheory.kummer_not_map_comap_le_sq :
    ∀ (A₀ K₀ E : Type) [CommRing A₀] [IsDedekindDomain A₀] [Field K₀] [CharZero K₀] [Algebra A₀ K₀]
      [IsFractionRing A₀ K₀] [Field E] [Algebra K₀ E] [FiniteDimensional K₀ E] [Algebra A₀ E]
      [IsScalarTower A₀ K₀ E] (N : ℕ), IsUnit (N : A₀) →
      ∀ s : Finset E, IntermediateField.adjoin K₀ (s : Set E) = ⊤ →
      (∀ x ∈ s, ∃ u : A₀ˣ, x ^ N = algebraMap A₀ E u) →
      ∀ P : Ideal (integralClosure A₀ E), P.IsPrime → P ≠ ⊥ →
        ¬ Ideal.map (algebraMap A₀ (integralClosure A₀ E))
          (P.comap (algebraMap A₀ (integralClosure A₀ E))) ≤ P ^ 2 := by sorry
