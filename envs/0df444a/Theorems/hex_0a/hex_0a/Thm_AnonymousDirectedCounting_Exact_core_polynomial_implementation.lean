-- Prove2me | Theorems.hex_0a.hex_0a.Thm_AnonymousDirectedCounting_Exact_core_polynomial_implementation
-- name    : AnonymousDirectedCounting.Exact.core_polynomial_implementation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:10:58.357265+00:00
-- url     : https://prove2.me/theorems/0a0aa7f6-1d75-47c1-8e41-38b4099ab15e
-- title:
--   Theorem 1 (local cost): the core algorithm has polynomial local computations
-- statement:
--   This is the local-computation part of Theorem 1.
--
--   There are a deterministic one-tape binary Turing machine $M$ and an injective binary encoding of the core algorithm's states such that, in every round of every admissible network in which an agent is still active, $M$ maps the agent's local input (leader count $\ell$, own encoded state, outdegree, and the compressed inbox listing each distinct received state once with its multiplicity, in any order) to the encoding of its new state followed by its output. Moreover, for every polynomial $p$ there are constants $C,k$, chosen before the network, such that on every admissible network on $n$ agents with at most $2^{p(n)}$ arcs per round each such local computation takes at most
--   $$
--   C\,(1+n)^k
--   $$
--   steps.
--
--   This is the clause of Theorem 1 stating that local computations take polynomial time in $n$ under the arc promise.
--
--   **Formalization Note** The clause is the platform predicate `HasPolynomialBinaryImplementation`, with machine model `BinaryMachine` and local input/output words `localInput`/`localOutput`.
-- source:
--   Di Luna, Viglietta, Computation in Anonymous Directed Dynamic Networks, STOC 2027 submission #455, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/455.pdf, printed p. 8 (PDF p. 10), Theorem 1 (second sentence: local computation time polynomial in n when each round has at most 2^{p(n)} arcs)

import Mathlib
import Definitions.hex_a7.hex_c4.Def_AnonymousDirectedCounting_Exact_Protocols
import Definitions.hex_b3.hex_23.Def_AnonymousDirectedCounting_Exact_LocalCost

set_option autoImplicit false

namespace AnonymousDirectedCounting.Exact

theorem core_polynomial_implementation :
    HasPolynomialBinaryImplementation coreProtocol := by sorry

end AnonymousDirectedCounting.Exact
