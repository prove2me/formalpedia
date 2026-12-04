-- Prove2me | Theorems.hex_10.hex_dc.Thm_cousin_semiprime_infinite_iff
-- name    : cousin_semiprime_infinite_iff
-- status  : Proved
-- author  : @mwm
-- created : 2026-12-04T04:19:01.484562+00:00
-- url     : https://prove2.me/theorems/10dc1d3e-e03c-5f83-9f36-1c31d304a7bb
-- title:
--   Cousin semiprime infinitude $\iff$ cousin prime pair infinitude
-- statement:
--   A **cousin semiprime** is a natural number that factors as the product $p(p+4)$ of a **cousin prime pair** — two primes differing by $4$. Formally, $\mathrm{IsCousinSemiprime}(n)$ asserts the existence of a prime $p$ such that $p+4$ is also prime and $n = p(p+4)$. The smallest examples are $21 = 3 \cdot 7$ and $77 = 7 \cdot 11$. The pattern $\{0, 4\}$ is the second admissible two-element shift after $\{0, 2\}$.
--
--   This theorem states that the cousin semiprime family is infinite if and only if the cousin prime pairs are:
--
--   $$
--   \{\, n \in \mathbb{N} \mid \mathrm{IsCousinSemiprime}(n) \,\}\ \text{is infinite}
--   \quad\Longleftrightarrow\quad
--   \{\, p \in \mathbb{N} \mid p\ \text{is prime} \wedge p+4\ \text{is prime} \,\}
--   \ \text{is infinite}.
--   $$
--
--   **Role and reuse.** The platform records the congruence, divisor and factorization structure of the cousin semiprimess across a family of proved lemmas, but every one of them is conditional on a single member and none asserts that the family is infinite; this statement supplies exactly that. It is the gap $4$ instance of the general gap-semiprime equivalence, and so any future advance on prime pairs separated by $4$ transports onto the cousin semiprimess and back with the two statements of equal difficulty. Infinitude is what upgrades the existing conditional lemmas to statements about infinitely many integers.
--
--   **Formalization Note** Both directions of the biconditional are part of the statement. In Lean the correspondence is definitional unpacking of $\mathrm{IsCousinSemiprime}$, transported across the already-recorded identification of gap $4$ with the cousin predicate; the two sets are written in set-builder form carrying the predicate $\mathrm{Infinite}$. No encoding, no choice and no prime-distribution input are involved, and no counting function, density or bounding constant enters the statement.
-- source:
--   Mission "Edenic semiprime" — proposal_description.md, section "Formalization targets"; cousin primes are the admissible pattern {0, 4}, https://en.wikipedia.org/wiki/Cousin_prime

import Mathlib
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime

import Mathlib
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime

theorem cousin_semiprime_infinite_iff :
    {n : ℕ | IsCousinSemiprime n}.Infinite ↔
      {p : ℕ | p.Prime ∧ (p + 4).Prime}.Infinite := by
  sorry
