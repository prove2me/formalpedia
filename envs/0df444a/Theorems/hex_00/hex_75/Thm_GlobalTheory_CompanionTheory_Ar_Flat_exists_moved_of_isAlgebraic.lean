-- Prove2me | Theorems.hex_00.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_moved_of_isAlgebraic
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.exists_moved_of_isAlgebraic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:04:13.344342+00:00
-- url     : https://prove2.me/theorems/00756039-620a-49a6-afdc-d3a96c39af5d
-- title:
--   Flat: exists moved of is Algebraic
-- statement:
--   The Flat construction uses the exists moved of is Algebraic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FixedByAutomorphismsMemField.lean#L53-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FixedByAutomorphismsMemField.lean#L53-L93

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

theorem GlobalTheory.CompanionTheory.Ar.Flat.exists_moved_of_isAlgebraic (F : IntermediateField ℚ ℂ)
    (hF : Cardinal.mk F ≤ Cardinal.aleph0) (c : ℂ) (hc : IsAlgebraic F c) (hcF : c ∉ F) :
    ∃ g : ℂ ≃+* ℂ, (∀ a ∈ F, g a = a) ∧ g c ≠ c := by sorry
