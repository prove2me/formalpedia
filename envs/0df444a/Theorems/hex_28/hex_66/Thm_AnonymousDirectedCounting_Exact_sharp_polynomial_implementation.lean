-- Prove2me | Theorems.hex_28.hex_66.Thm_AnonymousDirectedCounting_Exact_sharp_polynomial_implementation
-- name    : AnonymousDirectedCounting.Exact.sharp_polynomial_implementation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:23:14.251406+00:00
-- url     : https://prove2.me/theorems/2866ab23-ceb7-59be-b41d-95b38adcbd78
-- title:
--   Theorem 2 (local cost): polynomial binary implementation of the combined algorithm
-- statement:
--   This is the local-computation clause of Theorem 2.
--
--   The combined algorithm admits a binary implementation whose local computations take time polynomial in $n$ whenever the network has at most $2^{\mathrm{poly}(n)}$ arcs per round. Precisely: there are a single deterministic one-tape binary Turing machine and a single injective binary encoding of states such that, in every executed round of every admissible network, the machine maps the encoded local input (leader count, own old state, outdegree, and the compressed inbox listing each distinct received state once with its binary multiplicity, in any order) to the encoded new state and output; and for every polynomial $p$ with natural coefficients there are constants $C>0$ and $k$ such that on every admissible network with at most $2^{p(n)}$ arcs per round every such local computation takes at most $C(1+n)^k$ steps.
--
--   The source argues that vistas have polynomially many nodes until termination, that numerical labels have polynomial bit length, and that the single linear system per test is solved by exact Gaussian elimination in polynomial time.
--
--   **Formalization Note** The machine model and the arc promise are the platform's `BinaryMachine` and `ArcsPerRoundAtMost`; see `HasPolynomialBinaryImplementation`.
-- source:
--   Di Luna, Viglietta, STOC 2027 submission #455, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/455.pdf, Theorem 2 (printed p. 11, PDF p. 13); proof of Theorem 1, last paragraph (printed p. 9, PDF p. 11)

import Mathlib
import Definitions.hex_a7.hex_c4.Def_AnonymousDirectedCounting_Exact_Protocols
import Definitions.hex_b3.hex_23.Def_AnonymousDirectedCounting_Exact_LocalCost

set_option autoImplicit false

universe u

namespace AnonymousDirectedCounting.Exact

theorem sharp_polynomial_implementation :
    HasPolynomialBinaryImplementation sharpProtocol := by sorry

end AnonymousDirectedCounting.Exact
