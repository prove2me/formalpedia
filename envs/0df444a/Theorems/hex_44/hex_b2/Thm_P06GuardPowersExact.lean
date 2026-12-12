-- Prove2me | Theorems.hex_44.hex_b2.Thm_P06GuardPowersExact
-- name    : P06GuardPowersExact
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-12T05:38:49.088381+00:00
-- url     : https://prove2.me/theorems/44b27367-247b-51af-b3a2-63428f97cca5
-- title:
--   Exact ordinary degree for multiway guard powers via carry-free bit allocations
-- statement:
--   Let $r\ge2$ and $a_i\ge1$. Over $\mathbb F_2$, subject only to $\sum_i P_i=1$, the least ordinary degree of a certificate $1=\sum_i P_i^{a_i} A_i$ (maximum degree of the products before using the relation) is $1+M$, where $M$ is the largest sum of integers $0\le e_i<a_i$ with pairwise disjoint binary one-bits. The statement uses expanded monomials with like terms cancelled and proves feasibility at every budget exactly when that budget is at least $1+M$.
-- source:
--   Multiway guard powers, ordinary certificate degree, December 2026. Carry-free support is proved by the binary Frobenius expansion.

import Definitions.hex_ba.hex_4e.Def_P06GuardPowers

theorem P06GuardPowersExact : ∀ (r : Nat) (a : Fin r → Nat), 2 ≤ r → (∀ i, 0 < a i) →
    ∃ M : Nat, GuardPower.Bad a M ∧ (∀ j, GuardPower.Bad a j → j ≤ M) ∧
      ∀ m, GuardPower.Certificate a m ↔ M+1 ≤ m := by sorry
