-- Prove2me | Theorems.hex_31.hex_27.Thm_GlobalTheory_T_exists_localization_away_from_prime
-- name    : GlobalTheory.T.exists_localization_away_from_prime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:19:37.281521+00:00
-- url     : https://prove2.me/theorems/3127e0bb-aeb9-4ea8-b54b-7b3c97afe4ff
-- title:
--   T: exists localization away from prime
-- statement:
--   The T construction uses the exists localization away from prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalizationAwayFromPrimeStatement.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalizationAwayFromPrimeStatement.lean#L6-L8

import Mathlib
import Definitions.hex_13.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalizationAwayFromPrime
import Mathlib
import Definitions.hex_37.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalizationAwayFromPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_localization_away_from_prime : ∀ (F : Type) [Field F] [NumberField F] (p : ℕ), p.Prime → ∃ R : Subring F, IsPrincipalIdealRing R ∧
    ∀ x : F, x ∈ R ↔ ∃ s : ℕ, s.Coprime p ∧ IsIntegral ℤ ((s : F) * x) := by sorry
