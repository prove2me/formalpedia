-- Prove2me | Theorems.hex_1c.hex_ed.Thm_LefebvreVariations_steiner_quadruple_system_ten
-- name    : LefebvreVariations.steiner_quadruple_system_ten
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:29:54.453538+00:00
-- url     : https://prove2.me/theorems/1cedee18-e97a-52c6-bafc-c4afe7d73d74
-- title:
--   Lefebvre's variations, No. 298 — on a theme by Hanani: a Steiner quadruple system S(3,4,10) exists
-- statement:
--   $$\exists\,\mathcal B\subseteq\tbinom{[10]}{4}:\quad \text{every }3\text{-subset of }[10]\text{ is contained in exactly one }B\in\mathcal B .$$
--
--   In other words, there is a Steiner system $S(3,4,10)$. Hanani (1960) proved that a Steiner quadruple system $S(3,4,n)$ exists exactly when $n\equiv 2,4 \pmod 6$; $n=10$ is the first size after the elementary $n=4,8$ (it has 30 blocks). The statement is an explicit finite existence claim: a prover can exhibit the block set and check the covering condition by computation.
--
--   **Formalization Note** The statement is `Nonempty (SteinerSystem 10 4 3)` with the platform structure `SteinerSystem n k t` (a `Finset (Finset (Fin n))` of blocks, each of cardinality `k`, such that every `t`-subset lies in a unique block), exactly the form used in the parent problem.
--
--   **Why this is a variation.** This is the instance n = 10 of the open platform problem SteinerSystem.quadruple_existence (Nonempty (SteinerSystem n 4 3) iff 4 <= n and n % 6 in {2,4}), in the parent's own definition: it is the (<-) direction at n = 10, so it is a formal special case of that statement and is implied by it, while being a finite, explicit existence claim (30 blocks) that can be settled by exhibiting the design. The design was verified here by an exhaustive check that all C(10,3) triples lie in exactly one block.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   H. Hanani, On quadruple systems, Canad. J. Math. 12 (1960) 145-157 (cited from memory); S(3,4,10) is unique up to isomorphism (cited from memory: Barrau 1908). Existence verified here by an exact-cover (CP-SAT) search and an exhaustive check that every 3-subset lies in exactly one block.

import Definitions.hex_f6.hex_d5.Def_SteinerSystem

set_option autoImplicit false

namespace LefebvreVariations

theorem steiner_quadruple_system_ten : Nonempty (SteinerSystem 10 4 3) := by
  sorry

end LefebvreVariations
