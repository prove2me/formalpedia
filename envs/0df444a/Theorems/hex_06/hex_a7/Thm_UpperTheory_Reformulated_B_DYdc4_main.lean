-- Prove2me | Theorems.hex_06.hex_a7.Thm_UpperTheory_Reformulated_B_DYdc4_main
-- name    : UpperTheory.Reformulated.B.DYdc4.main
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:25:19.091064+00:00
-- url     : https://prove2.me/theorems/06a7f30b-a7e7-40ad-812a-e90665d557ee
-- title:
--   DYdc4: main
-- statement:
--   The DYdc4 construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsBis.lean#L3-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsBis.lean#L3-L24

import Mathlib
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.DYdc4.main :
    ∀ (n a : ℕ) (G : Finset (Fin n)),
      G.card = a → ∃ (τ : Equiv.Perm (Fin n)), ∀ (j : Fin n), (↑j : ℕ) < a ↔ (τ : Fin n → Fin n) j ∈ G := by sorry
