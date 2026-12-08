-- Prove2me | Theorems.hex_22.hex_18.Thm_TCS500_Atlas_TCS7172
-- name    : TCS500.Atlas.TCS7172
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:38.792046+00:00
-- url     : https://prove2.me/theorems/2218ba5d-4be5-546c-8f8c-4e721bd19fea
-- title:
--   Depth-first search in NC (TCS-7172)
-- statement:
--   Does there exist a logspace-uniform family of deterministic Boolean circuits of polynomial size and polylogarithmic depth that, on the adjacency matrix of every finite simple undirected graph, outputs a valid depth-first-search forest? The roots and the order of visiting neighbors may be chosen freely for each input.
--
--   For $n\ge 1$ the input is the $n\times n$ symmetric zero-diagonal adjacency matrix of a graph G on $V=\{1,\ldots ,n\}$. The output is a parent array $p\in \{0,\ldots ,n\}^{n}$, with 0 denoting a root. If $p(v)\ne 0$, require $\{v,p(v)\}\in E(G)$; repeatedly taking parents must reach 0 from every vertex. These parent edges define a rooted forest, and each connected component of G must be spanned by one of its trees. A vertex u is an ancestor of v if u lies on the tree path from v to its root. The forest is a DFS forest if, for every edge $\{u,v\}\in E(G)$, one endpoint is an ancestor of the other. For undirected graphs this is exactly the class of forests produced by recursive depth-first search under some choices of roots and neighbor orders. Encode each parent entry in $\lceil \log _{2}(n+1)\rceil$ bits. Each circuit $C_{n}$ has $n^{2}$ input bits and $n\lceil \log _{2}(n+1)\rceil$ output bits, uses AND and OR gates with at most two inputs and NOT gates with one input, and has size at most $O(n^{c})$ and depth at most $O((\log _{2}(n+2))^{k})$, for fixed constants c,k independent of n and G. Logspace uniformity means that one deterministic Turing machine, given $1^{n}$, writes the description of $C_{n}$ while using $O(\log (n+2))$ working space, excluding its read-only input and write-only output tapes. Correctness is required on every valid adjacency matrix; behavior on other bit strings is unrestricted. The empty graph has the empty output. No randomness or input-length-specific advice is supplied. NC here refers to computing a valid encoded output, rather than deciding a Boolean language.
--
--   Construct one circuit family satisfying all the stated correctness, uniformity, size and depth requirements, or prove that no such family exists. The output may be any valid DFS forest. A randomized algorithm, a quasipolynomial-size circuit family, an algorithm only for a restricted graph class, or a lower bound for one prescribed traversal order does not settle this question.
-- source:
--   TCS-7172, Depth-first search in NC, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7172. A. Aggarwal; R. J. Anderson A random NC algorithm for depth first search, Combinatorica 8(1), pp. 1–12 (1988). Direct publisher access failed; the randomized NC result is explicitly described in Chauhan, Datta and Praveen (2025), Section 1, reference [1]. https://doi.org/10.1007/BF02122548. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Uniform.lean (AtlasA.TCS7172).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS7172 :
    AtlasA.TCS7172 := by sorry
