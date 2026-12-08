-- Prove2me | Theorems.hex_08.hex_53.Thm_TCS500_Atlas_TCS6851
-- name    : TCS500.Atlas.TCS6851
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:50.217557+00:00
-- url     : https://prove2.me/theorems/08539669-3935-5ec8-9128-29832c7cbc90
-- title:
--   Deterministic approximation scheme for graph cover times (TCS-6851)
-- statement:
--   Is there a deterministic polynomial-time approximation scheme for the expected cover time of simple random walk from a specified starting vertex of an arbitrary finite connected undirected simple graph? Specifically, does there exist one deterministic algorithm $A$ such that, for every integer $q\ge2$, there are constants $C_q,a_q>0$ for which every allowed $n$-vertex input $(G,v,q)$ is processed within $C_q(n+1)^{a_q}$ bit operations and the output rational number $\widehat C\ge0$ satisfies
--
--
--   $$
--   \left|\widehat C-C(G,v)\right|\le\frac{C(G,v)}q?
--   $$
--
--
--   Here $C(G,v)$ is defined below. The runtime is polynomial in graph size for every fixed accuracy $1/q$; its exponent may depend on $q$. This restores the relative-approximation question actually stated by Aldous and Fill, rather than the unsupported exact-output wording in the imported draft.
--
--   The input graph has vertex set $\{1,\ldots,n\}$, where $n\ge1$, and no loops, parallel edges or edge weights. It is promised connected. Its encoding consists of $n$ in unary followed by its $n\times n$ adjacency matrix, a binary starting label $v\in\{1,\ldots,n\}$, and the integer accuracy parameter $q\ge2$ in binary, with standard self-delimiting integer fields. All graph families and degrees are allowed; in particular there is no bounded-degree or rapid-mixing promise.
--
--   For $n\ge2$, let $(X_t)_{t\ge0}$ be the discrete-time walk with $X_0=v$. At each step it independently chooses a uniformly random neighbor of its current vertex. It has no added holding probability. Define
--
--
--   $$
--   \tau_{\mathrm{cov}}=\min\{t\in\mathbb N_0:\{X_0,\ldots,X_t\}=V(G)\},\qquad C(G,v)=\mathbb E_v[\tau_{\mathrm{cov}}].
--   $$
--
--
--   The initial vertex is already visited at time zero, and time counts edge traversals. There is no requirement to return to $v$ after the last new vertex is visited. For $n=1$, put $C(G,v)=0$. Connectedness guarantees finite expectation. The quantity $\max_v C(G,v)$, often called the graph’s cover time, is related but is not substituted for the supplied-start expectation.
--
--   The algorithm is one uniform deterministic multitape Turing machine, with no random bits, advice or sampling oracle. Input processing, rational arithmetic and output writing count toward the runtime. Its output is a pair of binary integers representing a nonnegative rational with positive denominator. The required inequality holds for every input, not merely with high probability. When $n=1$, it requires output zero.
--
--   The integer $q$ represents reciprocal relative accuracy. This discretization covers any fixed requested $\varepsilon\in(0,1)$ by taking $q\ge\max\{2,1/\varepsilon\}$. The constants $C_q,a_q$ are independent of the graph and the starting vertex. No polynomial dependence on $q$ is demanded; that would be the stronger fully polynomial scheme. Nor is an exact numerator and denominator for the unknown expectation demanded.
--
--   Give a complete mathematically correct Lean-checked proof that an algorithm with the displayed correctness and runtime guarantees exists, or a Lean-checked proof of the negation of that existence statement. A positive answer must work at arbitrarily fine fixed relative accuracy on every allowed graph and starting vertex. A constant-factor estimate, a randomized approximation, a theorem restricted to trees or a promise on hitting times, and a procedure that computes only the worst-start maximum do not establish the stated scheme. An exponential-time exact formula by itself does not establish the polynomial-time guarantee.
-- source:
--   TCS-6851, Deterministic approximation scheme for graph cover times, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6851. David Aldous; James Allen Fill Reversible Markov Chains and Random Walks on Graphs, Unfinished monograph, recompiled 2014 without content changes; Chapter 6 originally dated 31 October 1994, Section 6.8.3, Open Problem 6.35 and its immediately preceding fixed-relative-error convention. https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch6.S8.html#SS3. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Chains.lean (Atlas500.GroupC.TCS6851).

import Definitions.hex_36.hex_f5.Def_TCS500_C_Circuits

theorem TCS500.Atlas.TCS6851 :
    Atlas500.GroupC.TCS6851 := by sorry
