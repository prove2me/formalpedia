-- Prove2me | Theorems.hex_44.hex_66.Thm_TCS7167BinaryISIS_planted_hard_iff
-- name    : TCS7167BinaryISIS.planted_hard_iff
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:41:10.79485+00:00
-- url     : https://prove2.me/theorems/4466c8ea-20a7-568d-bea4-643521dcae57
-- title:
--   Planted-target hardness is equivalent to the uniform-target assumption ISISHard
-- statement:
--   The average-case binary ISIS assumption is insensitive to how the target is drawn.
--
--   Let `plantedSolve S N` be the success probability of a solver on instances whose target is planted, that is $t = Ax \bmod q$ for a uniform binary $x$, so that a solution is guaranteed to exist; and let `solve S N` be the success probability with a uniform target, as in `ISISHard`.
--
--   Since $m = 8j\,2^j = 2 n \log_2 q$, the leftover hash lemma makes the two challenge distributions statistically close: they differ by at most $2^{-2j\,2^j}$, which is negligible in the input length $N$ because $N < 32(j+1)^2 4^{j+1}$ at level $j$.
--
--   Consequently, for every polynomial-time sampler, negligible success in one game is equivalent to negligible success in the other, and the planted-target assumption is the same statement as `ISISHard`. In particular the choice of uniform targets in `ISISHard`, which allows challenges with no solution at all, costs nothing, and a proof or a refutation of either form applies verbatim to the other.
-- source:
--   M. Ajtai, Generating hard instances of lattice problems, STOC 1996, pp. 99-108; R. Impagliazzo, L. Levin, M. Luby, Pseudo-random generation from one-way functions, STOC 1989 (leftover hash lemma); C. Gentry, C. Peikert, V. Vaikuntanathan, Trapdoors for hard lattices and new cryptographic constructions, STOC 2008, https://eprint.iacr.org/2007/432. Target: TCS-7167, https://vaclavrozhon.github.io/atlas/index.html#TCS-7167

import Definitions.hex_84.hex_c3.Def_TCS7167_BinaryISIS
open Atlas500.B TCS7167BinaryISIS

theorem TCS7167BinaryISIS.planted_hard_iff :
    (∀ S : Sampler Word Word, fastSampler id id S →
        negligible fun N => avg fun A : Matrix (level N) => avg fun x : Plant (level N) =>
          mean S id (tuple [unary N, output N A (syndrome A x), []])
            fun z => indicator (syndrome A (guess N z) = syndrome A x)) ↔ ISISHard := by sorry
