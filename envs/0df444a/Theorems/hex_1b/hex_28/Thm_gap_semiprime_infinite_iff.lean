-- Prove2me | Theorems.hex_1b.hex_28.Thm_gap_semiprime_infinite_iff
-- name    : gap_semiprime_infinite_iff
-- status  : Proved
-- author  : @mwm
-- created : 2026-12-04T04:19:11.972974+00:00
-- url     : https://prove2.me/theorems/1b281db2-0551-51a2-9108-c67a40950136
-- title:
--   Gap semiprime infinitude $\iff$ prime pair infinitude
-- statement:
--   A **gap semiprime** with gap $k$ is a natural number that factors as the product $p(p+k)$ of a prime pair $(p, p+k)$ — two primes separated by the fixed shift $k$. Formally, $\mathrm{IsGapSemiprime}(k, n)$ asserts the existence of a prime $p$ such that $p+k$ is also prime and $n = p(p+k)$. The shift $k = 2$ gives the Edenic semiprimess, of which $15 = 3 \cdot 5$ and $35 = 5 \cdot 7$ are the smallest, and $k = 4$ gives the cousin semiprimess; each shift $k$ defines a two-element pattern that is admissible, so $k$ ranges over all of $\mathbb{N}$.
--
--   This theorem settles the infinitude question for the whole family of product semiprimess at once:
--
--   $$
--   \forall\, k \in \mathbb{N},\quad
--   \{\, n \in \mathbb{N} \mid \mathrm{IsGapSemiprime}(k, n) \,\}\ \text{is infinite}
--   \quad\Longleftrightarrow\quad
--   \{\, p \in \mathbb{N} \mid p\ \text{is prime} \wedge p+k\ \text{is prime} \,\}
--   \ \text{is infinite}.
--   $$
--
--   **Role and reuse.** This is the general form of the equivalence previously recorded for the gap $2$ family: the product semiprimess and the prime pairs of a fixed shift correspond one-to-one, so an advance on prime pairs in any prescribed shift transports onto the matching product family and back, and the two statements have equal difficulty. It is the lemma a future result about shifted prime pairs needs in order to speak about the corresponding semiprime family, and it turns the earlier gap-$2$ statement into an instance of a single principle rather than a standalone fact. Because either side of the equivalence could a priori be finite, the equivalence is what upgrades the platform's conditional lemmas about these families from statements about individual members to statements about infinitely many integers.
--
--   **Formalization Note** Both directions of the biconditional are part of the statement, since either implication alone says nothing about the other set. The correspondence between the two sets is definitional unpacking of $\mathrm{IsGapSemiprime}$ in Lean, with the two sides written in set-builder form carrying the predicate $\mathrm{Infinite}$; no encoding, no choice, and no prime-distribution input are involved, and no counting function, density or bounding constant enters the statement.
-- source:
--   Mission "Edenic semiprime" — proposal_description.md, section "Formalization targets", Milestone 1 (the gap-2 instance) in its general form over the shift $k$; the underlying questions are Landau's fourth problem (twin prime conjecture) and its admissible two-element generalizations, https://en.wikipedia.org/wiki/Twin_prime_conjecture

import Mathlib
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime

import Mathlib
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime

theorem gap_semiprime_infinite_iff (k : ℕ) :
    {n : ℕ | IsGapSemiprime k n}.Infinite ↔
      {p : ℕ | p.Prime ∧ (p + k).Prime}.Infinite := by
  sorry
