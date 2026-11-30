-- Prove2me | Theorems.hex_38.hex_82.Thm_UpperTheory_Reformulated_B_Qh57_exists_perm_of_map_eq
-- name    : UpperTheory.Reformulated.B.Qh57.exists_perm_of_map_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:55.330098+00:00
-- url     : https://prove2.me/theorems/38828a20-0a06-4e45-8888-ccfb1d6f39ba
-- title:
--   Qh57: exists perm of map eq
-- statement:
--   The Qh57 construction uses the exists perm of map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsPermOfMapEq.lean#L3-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsPermOfMapEq.lean#L3-L19

import Mathlib
import Definitions.hex_cc.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsPermOfMapEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qh57.exists_perm_of_map_eq :
    ∀ {n : ℕ} (a b : Fin n → ℂ),
    Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val →
      ∃ (e : Equiv.Perm (Fin n)), ∀ (i : Fin n), b ((e : Fin n → Fin n) i) = a i := by sorry
