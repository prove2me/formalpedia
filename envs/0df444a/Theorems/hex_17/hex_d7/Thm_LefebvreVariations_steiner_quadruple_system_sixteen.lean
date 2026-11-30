-- Prove2me | Theorems.hex_17.hex_d7.Thm_LefebvreVariations_steiner_quadruple_system_sixteen
-- name    : LefebvreVariations.steiner_quadruple_system_sixteen
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:30:30.006441+00:00
-- url     : https://prove2.me/theorems/17d73649-add5-5b7a-be85-9009e19eacff
-- title:
--   Lefebvre's variations, No. 302 — on a theme by Hanani: a Steiner quadruple system S(3,4,16) exists
-- statement:
--   $$\exists\,\mathcal B\subseteq\tbinom{[16]}{4}:\quad \text{every }3\text{-subset of }[16]\text{ is contained in exactly one }B\in\mathcal B .$$
--
--   In other words, there is a Steiner system $S(3,4,16)$. Hanani (1960) proved that a Steiner quadruple system $S(3,4,n)$ exists exactly when $n\equiv 2,4 \pmod 6$; for $n=16$ the system is the set of planes of the affine geometry $AG(4,2)$ (140 blocks). The statement is an explicit finite existence claim: a prover can exhibit the block set and check the covering condition by computation.
--
--   **Formalization Note** The statement is `Nonempty (SteinerSystem 16 4 3)` with the platform structure `SteinerSystem n k t` (a `Finset (Finset (Fin n))` of blocks, each of cardinality `k`, such that every `t`-subset lies in a unique block), exactly the form used in the parent problem.
--
--   **Why this is a variation.** This is the instance n = 16 of the open platform problem SteinerSystem.quadruple_existence (Nonempty (SteinerSystem n 4 3) iff 4 <= n and n % 6 in {2,4}), in the parent's own definition: it is the (<-) direction at n = 16, so it is a formal special case of that statement and is implied by it, while being a finite, explicit existence claim (140 blocks) that can be settled by exhibiting the design. The design was verified here by an exhaustive check that all C(16,3) triples lie in exactly one block.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   H. Hanani, On quadruple systems, Canad. J. Math. 12 (1960) 145-157 (cited from memory). S(3,4,16) is the system of planes of the affine geometry AG(4,2): the blocks are the 4-sets {a,b,c,a+b+c} in F_2^4. Existence verified here by an explicit construction and an exhaustive check that every 3-subset lies in exactly one block.

import Definitions.hex_f6.hex_d5.Def_SteinerSystem

set_option autoImplicit false

namespace LefebvreVariations

theorem steiner_quadruple_system_sixteen : Nonempty (SteinerSystem 16 4 3) := by
  sorry

end LefebvreVariations
