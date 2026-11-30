-- Prove2me | Theorems.hex_44.hex_97.Thm_UpperTheory_exists_not_mem_mul_mem_ideal_of_forall_prime_pow_sup
-- name    : UpperTheory.exists_not_mem_mul_mem_ideal_of_forall_prime_pow_sup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:31:33.738788+00:00
-- url     : https://prove2.me/theorems/449784df-2750-4ea7-ba6f-344090d95ab3
-- title:
--   Upper Theory: exists not mem mul mem ideal of forall prime pow sup
-- statement:
--   The Upper Theory construction uses the exists not mem mul mem ideal of forall prime pow sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/ExistsNotMemMulMemIdealOfForallPrimePowSup.lean#L52-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/ExistsNotMemMulMemIdealOfForallPrimePowSup.lean#L52-L85

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_2e.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsNotMemMulMemIdealOfForallPrimePowSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg

theorem UpperTheory.exists_not_mem_mul_mem_ideal_of_forall_prime_pow_sup :
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (I p P : Ideal R), p.IsPrime → I ≤ p → (∀ a ∈ P, ∀ N : ℕ, ∃ s, s ∉ p ∧ s * a ∈ p ^ N ⊔ I) → ∃ y, y ∉ p ∧ ∀ a ∈ P, y * a ∈ I := by sorry
