-- Prove2me | Theorems.hex_1b.hex_9e.Thm_TCS7167BinaryISIS_planted_gap
-- name    : TCS7167BinaryISIS.planted_gap
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:41:10.642746+00:00
-- url     : https://prove2.me/theorems/1b9ef341-0b4f-51e8-a2bc-60da5667984b
-- title:
--   Planted and uniform binary ISIS targets differ by at most the leftover-hash loss
-- statement:
--   Let $j$ be the level of an input length $N$, so that the instance has $n = 2^j$ rows, modulus $q = 2^{4j}$ and $m = 8j\,2^j$ columns.
--
--   Two ways of drawing a binary ISIS challenge are compared for one and the same solver $S$:
--
--   - *uniform target*: draw $A$ uniformly and the target $t$ uniformly from $(\mathbb{Z}_q)^n$, independently of $A$. This is the game `solve` used by `ISISHard`; a solution need not exist.
--   - *planted target*: draw $A$ uniformly and a uniform binary plant $x \in \{0,1\}^m$, and set $t = Ax \bmod q$. Here a solution always exists.
--
--   In both games the solver sees the framed challenge $(1^N, \mathrm{output}\ N\ A\ t, \varepsilon)$ and wins when the first $m$ bits of its reply are a binary vector $x'$ with $A x' = t$.
--
--   The claim is that the two success probabilities differ by at most
--   $$\sqrt{q^n/2^m} = 2^{-2j\,2^j},$$
--   for **every** sampler $S$, with no efficiency hypothesis: the bound is information-theoretic. It is the leftover hash lemma for the family $x \mapsto Ax$, whose collision probability on distinct binary vectors is at most $q^{-n}$ because any two distinct binary vectors differ in some coordinate $l$, and the map that replaces column $l$ of $A$ by an arbitrary syndrome is injective on colliding matrices.
-- source:
--   M. Ajtai, Generating hard instances of lattice problems, STOC 1996, pp. 99-108; R. Impagliazzo, L. Levin, M. Luby, Pseudo-random generation from one-way functions, STOC 1989 (leftover hash lemma); C. Gentry, C. Peikert, V. Vaikuntanathan, Trapdoors for hard lattices and new cryptographic constructions, STOC 2008, https://eprint.iacr.org/2007/432. Target: TCS-7167, https://vaclavrozhon.github.io/atlas/index.html#TCS-7167

import Definitions.hex_84.hex_c3.Def_TCS7167_BinaryISIS
open Atlas500.B TCS7167BinaryISIS

theorem TCS7167BinaryISIS.planted_gap :
    ∀ (S : Sampler Word Word) (N : ℕ),
      |(avg fun A : Matrix (level N) => avg fun x : Plant (level N) =>
            mean S id (tuple [unary N, output N A (syndrome A x), []])
              fun z => indicator (syndrome A (guess N z) = syndrome A x)) - solve S N| ≤
        1 / (2:ℝ) ^ (2 * level N * 2 ^ level N) := by sorry
