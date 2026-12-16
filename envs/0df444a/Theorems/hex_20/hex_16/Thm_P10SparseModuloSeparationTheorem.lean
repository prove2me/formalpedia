-- Prove2me | Theorems.hex_20.hex_16.Thm_P10SparseModuloSeparationTheorem
-- name    : P10SparseModuloSeparationTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-16T19:59:07.936032+00:00
-- url     : https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78
-- title:
--   A polynomially bounded modulus separates a sparse Boolean monomial support
-- statement:
--   Let A contain at most k subsets of {0,…,n−1}, and encode each subset S as the integer Σ_{i∈S} 2^i. There is an integer 1 ≤ p ≤ 4(nk²+1) for which the codes of all distinct members of A are distinct modulo p. The modulus is not claimed to be prime. This combinatorial separation lemma underlies the sparse-ANF identity-testing approach; it is not the entire low-degree FBDD algorithm or its running-time bound.
-- source:
--   P10 sparse-difference FBDD research; a private proof of this separation fact also appears in the accepted proof of https://prove2.me/theorems/8a1c7dd5-393e-5242-ad89-ac5f78c1fa29.

import Definitions.hex_9b.hex_9c.Def_P10SparseModuloSeparation

theorem P10SparseModuloSeparationTheorem : P10SparseModuloSeparation := by sorry
