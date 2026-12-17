-- Prove2me | Theorems.hex_05.hex_a3.Thm_Sublemma_MO_mo_437752
-- name    : Sublemma.MO.mo_437752
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:52.581485+00:00
-- url     : https://prove2.me/theorems/05a3d256-4acd-59d5-9dd9-4b8a3f254e80
-- title:
--   Twin primes centered at twice a semiprime
-- statement:
--   # Twin primes centered at twice a semiprime
--   In the finite range of prime factors p ≤ q ≤ 20, there are exactly five
--   pairs for which both 2pq − 1 and 2pq + 1 are prime. This is a finite case
--   of the distribution problem posed in the question.
--
--   Source: https://mathoverflow.net/questions/437752
--   Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/437752

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_437752 : ((Finset.range 21).product (Finset.range 21) |>.filter
    (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 ≤ pq.2 ∧
      Nat.Prime (2 * pq.1 * pq.2 - 1) ∧ Nat.Prime (2 * pq.1 * pq.2 + 1))).card = 5 := by sorry
end Sublemma.MO
