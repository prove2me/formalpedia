-- Prove2me | Theorems.hex_39.hex_68.Thm_TCS500_Atlas_TCS6621
-- name    : TCS500.Atlas.TCS6621
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:48.014484+00:00
-- url     : https://prove2.me/theorems/39684a77-4af4-5aa1-ae29-710a75e87a33
-- title:
--   Rapid mixing of Glauber dynamics with \(\Delta +2\) colours (TCS-6621)
-- statement:
--   Are there absolute constants $C,c>0$ such that for every finite simple undirected graph $G$ with $n\ge1$ vertices and maximum degree $\Delta$, and every integer $q\ge\Delta+2$, the single-vertex heat-bath Glauber chain on proper labelled $q$-colourings satisfies
--
--   $$
--   t_{\mathrm{mix}}(1/4)\le Cn^c?
--   $$
--
--    The constants must be independent of the graph, its degree and the number of colours. This retains the previously selected degree-uniform polynomial target; the time unit is one vertex update, not a sweep or a bit operation.
--
--   Let $V(G)=[n]=\{1,\ldots,n\}$, and let $E(G)$ be a set of unordered pairs of distinct vertices. There are no loops or parallel edges. Set $N_G(v)=\{u:\{u,v\}\in E(G)\}$ and $\Delta=\max_v|N_G(v)|$. The state space is
--
--   $$
--   \Omega_{G,q}=\{\sigma:[n]\to[q]:\sigma(u)\ne\sigma(v)\text{ for every }\{u,v\}\in E(G)\},
--   $$
--
--    where $[q]=\{1,\ldots,q\}$. Colours are labelled and may be unused. There is no constraint on colour-class sizes, and no prescribed partial colouring or vertex-specific list. The state space is nonempty for the stated colour range.
--
--   At each discrete step, choose $v$ uniformly from $[n]$. Given the current state $\sigma$, form the available set
--
--   $$
--   A_\sigma(v)=[q]\setminus\{\sigma(u):u\in N_G(v)\}.
--   $$
--
--    Choose a colour uniformly from $A_\sigma(v)$, assign it to $v$, and leave every other vertex unchanged. The set has at least $q-\Delta\ge2$ elements and includes the current colour; staying in the same colouring is allowed. The choices at successive steps are made from these conditional distributions. Let $P$ be the resulting finite stochastic matrix and let $P^t(\sigma,\tau)$ be its $t$-step transition probabilities, with $P^0$ the identity matrix. The chain is reversible with respect to $\pi(\sigma)=1/|\Omega_{G,q}|$, the uniform law on all proper labelled colourings. In this range it is irreducible and has self-loops, so that this stationary law is approached from every state.
--
--   Use [worst-start total variation mixing time](https://vaclavrozhon.github.io/atlas/definitions.html#probability-distance) at tolerance $1/4$, over every proper initial colouring. Denote it by $t_{\mathrm{mix}}(1/4)$. The chain is ergodic in the stated range.
--
--   A step updates one vertex. No factor of $n$ is absorbed into the time unit, and uniform sampling from a potentially large colour set is part of the mathematical transition rule. Thus the statement concerns the convergence rate of a specified chain, not an implementation bound polynomial only in $n$ for operations on $\log q$-bit colour names. If a graph is encoded for formalization, use its explicit vertex and edge lists and the binary integer $q$; no succinct graph representation is intended.
--
--   The bound is simultaneous for all finite degrees and all $q\ge\Delta+2$, including $q$ unbounded as a function of $n$. A theorem of the form $C_{\Delta,q}n^{c_{\Delta,q}}$ for each fixed pair of parameters does not automatically meet it. No girth, treewidth, chordality, planarity, expansion or random-graph assumption is imposed. Girth is the shortest cycle length, with infinity for a forest. A fixed multiplicative slack $q\ge(1+\delta)\Delta$, with $\delta>0$, does not cover $q=\Delta+2$ uniformly as $\Delta$ increases.
--
--   The heat-bath convention differs from proposing a uniformly random colour from all $[q]$ and rejecting a conflict, often also called Glauber or Metropolis dynamics. In the heat-bath chain, every proposed colour is available; in the latter chain, unsuccessful proposals contribute further holding probability. Flip dynamics can recolour an entire two-colour component and is a third chain. Related results must retain their update convention and comparison costs. The present question fixes the heat-bath chain exactly.
--
--   Give a complete Lean-checked proof of the displayed uniform polynomial bound, or a complete Lean-checked proof of its failure. An affirmative proof must supply absolute $C,c$ working for every graph, degree, colour count and initial proper colouring in the definition. A negative answer must show that for every proposed $C,c$ there are eligible $n,G,q$ with $t_{\mathrm{mix}}(1/4)>Cn^c$; one slow instance does not refute every polynomial. Polynomial mixing only for each fixed degree with an uncontrolled exponent, larger multiplicative palette slack, restricted graphs, a different dynamics, or an unspecified faster sampler is not the required bound. This is an exact asymptotic proposition about the specified chain, not a request to approximate a finite mixing time to the numerical benchmark tolerance.
-- source:
--   TCS-6621, Rapid mixing of Glauber dynamics with \(\Delta +2\) colours, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6621. Marc Heinrich Glauber dynamics for colourings of chordal graphs and graphs of bounded treewidth, v2,3 November2020, introduction and Conjecture1; full contribution statements. Its initial chain chooses a proposal uniformly from all colours and rejects conflicts; the retained card explicitly uses heat-bath updates. https://arxiv.org/abs/2010.16158. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Chains.lean (Atlas500.GroupC.TCS6621).

import Definitions.hex_36.hex_f5.Def_TCS500_C_Circuits

theorem TCS500.Atlas.TCS6621 :
    Atlas500.GroupC.TCS6621 := by sorry
