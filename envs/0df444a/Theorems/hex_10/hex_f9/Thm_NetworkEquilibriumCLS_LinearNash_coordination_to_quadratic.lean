-- Prove2me | Theorems.hex_10.hex_f9.Thm_NetworkEquilibriumCLS_LinearNash_coordination_to_quadratic
-- name    : NetworkEquilibriumCLS.LinearNash.coordination_to_quadratic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:03:33.991742+00:00
-- url     : https://prove2.me/theorems/10f95acf-4c18-5f29-a50f-c8b38d9bcf4f
-- title:
--   Network-Coordination-Nash reduces to Quadratic-KKT with the identity decoder
-- statement:
--   There is a polynomial-time map $f$ on binary strings, with output length at most $(|x|+1)^c+c$ for a fixed $c$, such that for every valid encoding $x$ of a binary-action network coordination game $G$ with $N\ge1$ players:
--
--   1. $f(x)$ encodes a quadratic objective $p_G(z)=\tfrac12 z^\top Qz+c^\top z$ on $[0,1]^N$ (symmetric rational $Q$ with zero diagonal) that equals $-\Phi_G$ up to an additive constant, where
--   $$\Phi_G(x)=\sum_{(i,j)\in E}\big[(1-x_i)(1-x_j)A^{ij}_{00}+(1-x_i)x_jA^{ij}_{01}+x_i(1-x_j)A^{ij}_{10}+x_ix_jA^{ij}_{11}\big];$$
--   2. every exact KKT point of $p_G$, written as a rational vector, is, as the same string, an exact Nash equilibrium of $G$.
--
--   By Lemma 2.4, the Nash equilibria of $G$ are exactly the KKT points of $\min_{x\in[0,1]^N}-\Phi_G(x)$, so Network-Coordination-Nash reduces to Quadratic-KKT with the identity as decoder. Together with the CLS membership of Quadratic-KKT this gives the membership half of Main Theorem 2.
--
--   **Formalization Note** The output length bound is stated explicitly so that answer-length exponents can be transported along the reduction; polynomial time is measured on Cook's one-tape machines.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Lemma 2.4 (p.7) and Main Theorem 2 (p.2), membership direction

import Mathlib
import Definitions.hex_98.hex_93.Def_NetworkEquilibriumCLS_LinearNash_Complexity

namespace NetworkEquilibriumCLS.LinearNash

theorem coordination_to_quadratic :
    ∃ f : List Bool → List Bool, PolyTime f ∧
      (∃ c : ℕ, ∀ x, (f x).length ≤ (x.length + 1) ^ c + c) ∧
      ∀ x, coordinationSearch.valid x → quadraticSearch.valid (f x) ∧
        ∀ t, quadraticSearch.answer (f x) t → coordinationSearch.answer x t := by sorry

end NetworkEquilibriumCLS.LinearNash
