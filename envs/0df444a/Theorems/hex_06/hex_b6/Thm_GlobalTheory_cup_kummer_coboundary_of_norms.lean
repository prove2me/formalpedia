-- Prove2me | Theorems.hex_06.hex_b6.Thm_GlobalTheory_cup_kummer_coboundary_of_norms
-- name    : GlobalTheory.cup_kummer_coboundary_of_norms
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:50:48.802138+00:00
-- url     : https://prove2.me/theorems/06b6728c-3df6-4340-ac82-e67595e9de7d
-- title:
--   Global Theory: cup kummer coboundary of norms
-- statement:
--   The Global Theory construction uses the cup kummer coboundary of norms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupKummerCoboundaryOfNorms.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupKummerCoboundaryOfNorms.lean#L9-L18

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_14.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCarryCocycleCoboundaryOfNormsStatement
import Definitions.hex_f1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCarryCoboundaryTwistCochainStatement
import Definitions.hex_5f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZmodCocycleEqCoboundaryOfUnitTwistedCocycleStatement
import Definitions.hex_56.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupKummerCoboundaryOfNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial

theorem GlobalTheory.cup_kummer_coboundary_of_norms : ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (N : ℕ) (ζ : Ω), 0 < N →
  IsPrimitiveRoot ζ N → (∀ g : Ω ≃ₐ[K] Ω, g ζ = ζ) →
  (∀ (L : IntermediateField K Ω), FiniteDimensional K L → ∀ c : K, c ≠ 0 → ∃ x : L, Algebra.norm K x = c) →
  ∀ (a b : K) (α β : Ω), a ≠ 0 → b ≠ 0 → α ^ N = algebraMap K Ω a → β ^ N = algebraMap K Ω b →
  ∃ η : (Ω ≃ₐ[K] Ω) → ZMod N, IsLocallyConstant η ∧ ∀ g h, kum ζ α g * kum ζ β h = η h - η (g * h) + η g := by sorry
