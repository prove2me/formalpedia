-- Prove2me | Theorems.hex_11.hex_ea.Thm_TCS500_Atlas_TCS7160
-- name    : TCS500.Atlas.TCS7160
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:47.605072+00:00
-- url     : https://prove2.me/theorems/11ea99f1-c5c4-510b-a68f-89de341dc013
-- title:
--   Small-Set Expansion Hypothesis (TCS-7160)
-- statement:
--   For every rational constant $\eta \in (0,1/2)$, is there a rational constant $\delta \in (0,1/2)$ such that the following promise problem is NP-hard under deterministic polynomial-time many-one reductions? Given a regular graph G on n vertices with $\delta n$ an integer, distinguish YES: some $S\subseteq V(G)$ with $|S|=\delta n$ has $\Phi _{G}(S)\le \eta$, from NO: every $S\subseteq V(G)$ with $|S|=\delta n$ has $\Phi _{G}(S)\ge 1- \eta$.
--
--   Use finite simple undirected d-regular graphs $G=([n],E), n\ge 2$ and $d\ge 1$, given explicitly by their adjacency matrices. Regular means that every vertex has exactly d neighbours; d is not a fixed constant or an extra promise. For nonempty $S, \partial _{G} S$ is the set of edges with exactly one endpoint in S, and $\Phi _{G}(S)=|\partial _{G} S|/(d|S|)$. Internal edges contribute twice to d|S| and zero to the boundary. This is normalized edge expansion, not the number of outside neighbours. The graph has no promised connectivity, geometry or spectral gap. The constants $\eta ,\delta$ are chosen before the input; they are not parameters tending to zero with n. For $\delta =a/b$ in lowest terms, inputs have n a positive multiple of b, so exact set size has no rounding ambiguity. The YES and NO cases are disjoint since $\eta <1/2$; inputs meeting neither case have no required decision answer. NP-hardness means that for every language L with polynomially checkable witnesses, a deterministic polynomial-time map sends each $x\in L$ to a YES graph and each $x\notin L$ to a NO graph. Equivalently, it suffices to supply such a reduction from Boolean satisfiability. Reduction constants and the polynomial exponent may depend on $\eta$ and its chosen $\delta$. The card fixes the unweighted regular-graph, exact-cardinality version of the imported question; weighted-volume, randomized-hardness and size-interval versions must be identified when cited.
--
--   A positive resolution proves the stated NP-hardness for every $\eta$ by choosing $\delta$ and giving a valid promise-preserving reduction. A negative resolution refutes this quantified hardness statement for some fixed $\eta$. Polynomial-time algorithms for every fixed $\delta$ at that $\eta$ would refute the hardness claim under $\mathrm{P}\ne \mathrm{NP}$; an algorithm alone must not be called an unconditional disproof of NP-hardness. Results restricted to special graph classes or allowing a different output set size do not automatically settle this formulation.
-- source:
--   TCS-7160, Small-Set Expansion Hypothesis, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7160. Prasad Raghavendra; David Steurer Graph expansion and the unique games conjecture, STOC 2010, pp. 755–764. Author’s full paper checked: expansion profile and Problem 1 (exact normalized set size), and the reduction from small-set expansion to Unique Games. https://doi.org/10.1145/1806689.1806792. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Reductions.lean (Atlas500.GroupC.TCS7160).

import Definitions.hex_fe.hex_80.Def_TCS500_C_Proofs

theorem TCS500.Atlas.TCS7160 :
    Atlas500.GroupC.TCS7160 := by sorry
