-- Prove2me | Theorems.hex_06.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_moved_of_transcendental
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.exists_moved_of_transcendental
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:46:14.233353+00:00
-- url     : https://prove2.me/theorems/06873c18-e83d-4f2a-9bab-0fe7fec203cd
-- title:
--   Flat: exists moved of transcendental
-- statement:
--   The Flat construction uses the exists moved of transcendental property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FixedByAutomorphismsMemField.lean#L26-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FixedByAutomorphismsMemField.lean#L26-L51

import Mathlib
import Definitions.hex_9b.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ExtensionEmbeddings_ExtEmb
import Definitions.hex_cc.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FixedByAutomorphismsMemField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Cardinal Polynomial IntermediateField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.exists_moved_of_transcendental (F : IntermediateField ℚ ℂ)
    (hF : Cardinal.mk F ≤ Cardinal.aleph0) (c : ℂ) (hc : Transcendental F c) :
    ∃ g : ℂ ≃+* ℂ, (∀ a ∈ F, g a = a) ∧ g c ≠ c := by sorry
