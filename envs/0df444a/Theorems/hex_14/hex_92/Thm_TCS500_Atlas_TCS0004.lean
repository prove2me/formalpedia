-- Prove2me | Theorems.hex_14.hex_92.Thm_TCS500_Atlas_TCS0004
-- name    : TCS500.Atlas.TCS0004
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:24.98975+00:00
-- url     : https://prove2.me/theorems/149226d8-b26a-522a-b391-526201d2460f
-- title:
--   L versus NL (TCS-0004)
-- statement:
--   Is $\mathrm{L}=\mathrm{NL}$? Equivalently, do there exist a single deterministic Turing machine $A$ and a constant $C\in\mathbb N_{\ge1}$ such that, for every $n\ge1$, directed graph $G$ on $[n]=\{1,\ldots,n\}$, and $s,t\in[n]$, the machine halts, correctly decides whether $t$ is reachable from $s$, and visits at most
--
--
--   $$
--   C\left\lceil\log_2(n+2)\right\rceil
--   $$
--
--
--   work-tape cells? The graph is given explicitly by its adjacency matrix; the input is read-only. The machine and constant must work for all input sizes.
--
--   A directed graph has a set $E\subseteq[n]\times[n]$ of ordered edges. Self-loops are allowed. Reachability asks whether there are vertices $v_0=s,\ldots,v_\ell=t$, with $\ell\ge0$, such that $(v_{i-1},v_i)\in E$ for every $1\le i\le\ell$. In particular $s=t$ is a yes instance. No degree, planarity, acyclicity or unique-path restriction is imposed.
--
--   The input contains a self-delimiting binary encoding of $n$, all $n^2$ adjacency bits in row order, and $s,t$ in fixed-length binary vertex fields. Its bit length is $N=\Theta(n^2)$, so logarithmic bounds in $N+2$ and $n+2$ agree up to constants. Malformed strings, including invalid dimensions and vertex fields, are rejected with logarithmic workspace in their actual length. A validity check does not need to store the matrix. The representation is an explicit string, not an adjacency oracle or a circuit describing a much larger graph.
--
--   The computation uses a fixed finite program, a read-only input tape bounded by endmarkers, and a fixed number of initially blank read/write work tapes over fixed finite alphabets. Heads move by ordinary Turing-machine steps. Space is the total number of distinct work-tape cells visited during the computation, including blank cells crossed by heads, all counters, stacks and auxiliary records. The finite control and read-only input cells are uncharged. There is no advice depending on input size, oracle, random tape, external storage, writable input or extra tape whose contents can temporarily be borrowed. The output is a single accept/reject decision. Input rescanning and arbitrary finite computation are permitted, but every input must eventually halt.
--
--   Use [L and NL](https://vaclavrozhon.github.io/atlas/definitions.html#space) with the read-only input and work-space convention above. A nondeterministic branch may be clocked in polynomial time because the number of logspace configurations is polynomial.
--
--   Directed reachability is NL-complete under deterministic logarithmic-space many-one reductions. Such a reduction writes one polynomial-length instance and preserves its yes/no answer while using logarithmic workspace; output bits can be recomputed when composing it with another small-space machine. Thus a positive answer for the specified matrix representation implies $\mathrm{NL}\subseteq\mathrm{L}$, and $\mathrm{L}\subseteq\mathrm{NL}$ already holds.
--
--   Give a complete Lean-checked proof or refutation of $\mathrm{L}=\mathrm{NL}$, using the stated uniform machine model. An affirmative reachability solution must specify one machine and a constant, and prove correctness, termination, malformed-input handling and the space bound on every input. A negative solution must exclude every such machine: equivalently, for every always-halting correct deterministic reachability decider and every constant $C$, some valid instance exceeds $C\lceil\log_2(n+2)\rceil$ visited work cells. A class-based argument must establish the equivalence to this concrete reachability target. A lower bound for one search procedure, or a successful algorithm restricted to undirected graphs, using advice, nondeterminism or a higher power of logarithmic space, is insufficient. No numerical approximation of a resource bound answers this exact class-equality question.
-- source:
--   TCS-0004, L versus NL, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0004. Avi Wigderson Mathematics and Computation, March 2018 draft, Section 14.1, Conjecture 14.8 and the configuration-graph interpretation https://www.math.ias.edu/files/mathandcomp.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Finite.lean (AtlasA.TCS0004).

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations

theorem TCS500.Atlas.TCS0004 :
    AtlasA.TCS0004 := by sorry
