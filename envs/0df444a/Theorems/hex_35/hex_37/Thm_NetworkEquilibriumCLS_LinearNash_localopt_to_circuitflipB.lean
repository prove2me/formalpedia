-- Prove2me | Theorems.hex_35.hex_37.Thm_NetworkEquilibriumCLS_LinearNash_localopt_to_circuitflipB
-- name    : NetworkEquilibriumCLS.LinearNash.localopt_to_circuitflipB
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:20:19.203989+00:00
-- url     : https://prove2.me/theorems/35376cbd-b972-52ad-99df-0dc58b58ca12
-- title:
--   LocalOpt reduces to size-bounded Circuit-Flip (JPY88, Theorem 1)
-- statement:
--   **Circuit-Flip is PLS-hard, already on circuits with at least as many gates as inputs** (Johnson–Papadimitriou–Yannakakis 1988, Theorem 1).
--
--   The PLS-complete problem **LocalOpt** has the following instances. An instance is a pair of Boolean circuits $(P,G)$ on $n$-bit nodes: $P$ computes an integer potential and $G$ a proposed neighbour. An answer is a node $v$ with $P(G(v))\le P(v)$.
--
--   **Size-bounded Circuit-Flip** (`circuitFlipBSearch`) is defined as follows. An instance is a feedback-free AND/OR/NOT circuit $C$ with $n$ inputs and at least $n$ gates. An answer is an input $s\in\{0,1\}^n$ with
--
--   $$\mathrm{val}(C(s\oplus e_i))\le\mathrm{val}(C(s))\qquad\text{for all }0\le i<n,$$
--
--   where $\mathrm{val}$ reads the output bits as a binary number.
--
--   The theorem asserts a polynomial-time search reduction
--
--   $$\textsc{LocalOpt}\le_{\mathrm{PLS}}\textsc{Circuit-Flip}_{\,n\le|C|}.$$
--
--   That is, there are polynomial-time maps $f$ (instances) and $g$ (answers) such that, for every valid instance $x$ of LocalOpt:
--
--   1. $f(x)$ is a valid instance;
--   2. $g(x,t)$ is an answer of $x$ for every answer $t$ of $f(x)$.
--
--   This is the first link of the classical chain proving Local Max-Cut PLS-complete. The size bound matches the convention of the source that a circuit's size counts its inputs; it guarantees that answers are no longer than instances.
-- source:
--   D. S. Johnson, C. H. Papadimitriou, M. Yannakakis, How easy is local search?, J. Comput. System Sci. 37 (1988) 79-100, Section 4, Theorem 1 (Circuit Flip is PLS-complete) and its proof, pp.86-87

import Definitions.hex_34.hex_e1.Def_NetworkEquilibriumCLS_LinearNash_CircuitFlipB
import Definitions.hex_11.hex_b0.Def_ConstrSOSP_LocalOpt
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces

theorem NetworkEquilibriumCLS.LinearNash.localopt_to_circuitflipB : CardinalMatching.SearchReduces ConstrSOSP.LocalOpt NetworkEquilibriumCLS.LinearNash.circuitFlipBSearch := by sorry
