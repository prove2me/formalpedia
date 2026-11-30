-- Prove2me | Theorems.hex_32.hex_a2.Thm_GlobalTheory_CompanionTheory_Ggeo_extend_to_fraction_field_relay
-- name    : GlobalTheory.CompanionTheory.Ggeo.extend_to_fraction_field_relay
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:20:44.566838+00:00
-- url     : https://prove2.me/theorems/32a27076-b4e9-4b8a-b84a-57123d149715
-- title:
--   Ggeo: extend to fraction field relay
-- statement:
--   The Ggeo construction uses the extend to fraction field relay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExtendToFractionField.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExtendToFractionField.lean#L7-L8

import Mathlib
import Definitions.hex_b8.hex_be.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ExtendsToFractionField
import Definitions.hex_c0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExtendToFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo

theorem GlobalTheory.CompanionTheory.Ggeo.extend_to_fraction_field_relay : ∀ (O F L : Type) [CommRing O] [Field F] [CommRing L] (β : O →+* F) (θ : O →+* L), Subfield.closure (Set.range β) = ⊤ → (∀ b, β b ≠ 0 → IsUnit (θ b)) → (∀ a, β a = 0 → θ a = 0) → ∃ χ : F →+* L, χ.comp β = θ := by sorry
