-- Prove2me | Theorems.hex_39.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_marking_of_convex_family
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.exists_marking_of_convex_family
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:03:54.280824+00:00
-- url     : https://prove2.me/theorems/39e69ca3-e24c-4425-bdff-5c6158e7258f
-- title:
--   Flat: exists marking of convex family
-- statement:
--   The Flat construction uses the exists marking of convex family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HolomorphicGroupLawGerm.lean#L91-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HolomorphicGroupLawGerm.lean#L91-L114

import Mathlib
import Definitions.hex_30.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsConstAddEquivOfRangeEq
import Definitions.hex_49.hex_63.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicGroupLawGerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
variable {n g : ℕ} {Λ : Type} [AddCommGroup Λ] [Countable Λ]
  {Γ : (Fin n → ℂ) → AddSubgroup (Fin g → ℂ)} {Q : (Fin n → ℂ) → (Fin g → ℂ) → (Fin g → ℂ) → ℝ}
  {e : Λ → Λ → ℝ}

theorem GlobalTheory.CompanionTheory.Ar.Flat.exists_marking_of_convex_family {B : Set (Fin n → ℂ)} {b₀ : Fin n → ℂ} (hb₀ : b₀ ∈ B)
    (H : ∀ b ∈ B, ∃ U : Set (Fin n → ℂ), IsOpen U ∧ Convex ℝ U ∧ U ⊆ B ∧ b₀ ∈ U ∧ b ∈ U ∧
      ∃ P, IsHolMarkingOn Γ Q e U P) :
    ∃ P, IsHolMarkingOn Γ Q e B P := by sorry
