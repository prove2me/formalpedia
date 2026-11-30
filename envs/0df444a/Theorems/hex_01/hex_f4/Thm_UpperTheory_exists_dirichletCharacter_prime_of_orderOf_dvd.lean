-- Prove2me | Theorems.hex_01.hex_f4.Thm_UpperTheory_exists_dirichletCharacter_prime_of_orderOf_dvd
-- name    : UpperTheory.exists_dirichletCharacter_prime_of_orderOf_dvd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:31:21.626311+00:00
-- url     : https://prove2.me/theorems/01f49277-d7bd-4855-9a8e-716aed43ad60
-- title:
--   Upper Theory: exists dirichlet Character prime of order Of dvd
-- statement:
--   The Upper Theory construction uses the exists dirichlet Character prime of order Of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/ExistsDirichletCharacterPrimeOfOrderOfDvd.lean#L3-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/ExistsDirichletCharacterPrimeOfOrderOfDvd.lean#L3-L31

import Mathlib
import Definitions.hex_d6.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExistsDirichletCharacterPrimeOfOrderOfDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.exists_dirichletCharacter_prime_of_orderOf_dvd :
    ∀ (O : Type) [CommRing O] [IsDomain O] (N : ℕ) [NeZero N] (ψ : DirichletCharacter O N) (p : ℕ), p.Prime → orderOf ψ ∣ p - 1 → ∃ ξ : DirichletCharacter O p, orderOf ξ = orderOf ψ := by sorry
