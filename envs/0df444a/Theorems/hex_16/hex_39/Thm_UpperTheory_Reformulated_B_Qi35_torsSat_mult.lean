-- Prove2me | Theorems.hex_16.hex_39.Thm_UpperTheory_Reformulated_B_Qi35_torsSat_mult
-- name    : UpperTheory.Reformulated.B.Qi35.torsSat_mult
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:33:36.606862+00:00
-- url     : https://prove2.me/theorems/1639f3c1-a370-4833-a345-0af8bde345db
-- title:
--   Qi35: tors Sat mult
-- statement:
--   The Qi35 construction uses the tors Sat mult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TorsSatMult.lean#L3-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TorsSatMult.lean#L3-L25

import Mathlib
import Definitions.hex_0e.hex_4b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TorsSatMult
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qi35.torsSat_mult :
    ∀ {M : Type} [inst : AddCommGroup M] (L : Set M)
    (N : Submodule ℤ M),
    (∀ x ∈ L, ∃ (n : ℤ), n ≠ (0 : ℤ) ∧ n • x ∈ N) → ∀ x ∈ Submodule.span ℤ L, ∃ (n : ℤ), n ≠ (0 : ℤ) ∧ n • x ∈ N := by sorry
