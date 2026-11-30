-- Prove2me | Theorems.hex_03.hex_7f.Thm_UpperTheory_Reformulated_B_Qi3_finset_prod_dvd_of_prime_of_dvd_imp_eq
-- name    : UpperTheory.Reformulated.B.Qi3.finset_prod_dvd_of_prime_of_dvd_imp_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:14:47.11519+00:00
-- url     : https://prove2.me/theorems/037fbf56-5551-4af9-b3b7-a64952db58b5
-- title:
--   Qi3: finset prod dvd of prime of dvd imp eq
-- statement:
--   The Qi3 construction uses the finset prod dvd of prime of dvd imp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ProdPrimesDvd.lean#L3-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ProdPrimesDvd.lean#L3-L23

import Mathlib
import Definitions.hex_1b.hex_9b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProdPrimesDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qi3.finset_prod_dvd_of_prime_of_dvd_imp_eq :
    ∀ {M ι : Type} [inst : CommRing M] (f : ι → M) (y : M)
    (s : Finset ι),
    (∀ a ∈ s, Prime (f a)) → (∀ a ∈ s, ∀ b ∈ s, f a ∣ f b → a = b) → (∀ a ∈ s, f a ∣ y) → ∏ a ∈ s, f a ∣ y := by sorry
