-- Prove2me | Theorems.hex_42.hex_a3.Thm_TCS500_Atlas_TCS6505
-- name    : TCS500.Atlas.TCS6505
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:50:08.300017+00:00
-- url     : https://prove2.me/theorems/42a33feb-48c8-56de-aa14-d5e20cacb9c2
-- title:
--   One-cycle versus two-cycles conjecture (TCS-6505)
-- statement:
--   Is the following conjecture true? For every fixed sublinear local-memory exponent $0<\delta<1$, every uniform randomized MPC algorithm $A$ that distinguishes a single cycle of length $n$ from two disjoint cycles of length $n/2$, with high probability and linear total memory as specified below, requires $\Omega(\log n)$ worst-case synchronous rounds. More precisely, for every fixed positive integer confidence parameter $h$, there must be constants $c_{A,h}>0$ and $n_{A,h}$ such that
--
--
--   $$
--   T_A(n,h)\ge c_{A,h}\log_2 n
--   $$
--
--
--   for every even $n\ge n_{A,h}$. Correctness has probability at least $1-n^{-h}$ on each promised graph and every admissible initial placement of its edge list.
--
--   The input is an edge list of a simple undirected graph with vertex set $\{1,\ldots,n\}$, for even $n\ge6$. It is promised to consist either of one cycle through all $n$ vertices or of exactly two disjoint cycles, each through $n/2$ vertices. Every edge appears once as its pair of endpoints; the orientation of that pair and list order are arbitrary. Both cases have exactly $n$ edges and degree two at every vertex. The vertex names carry no order around a cycle. Inputs outside the promise impose no correctness requirement.
--
--   Here is a fixed finite-word version of linear-total-space MPC. For a fixed $\delta$, use $p(n)=\lceil n^{1-\delta}\rceil$ machines, indexed from one to $p(n)$. For each fixed $h$, the algorithm may choose constants $K_h\ge4$ and an integer $B_h\ge2$, independent of $n$. A word has $B_h\lceil\log_2(n+2)\rceil$ bits. Each machine can store at most $K_h\lceil n^\delta\rceil$ words, including its input, work state and communication buffers. Thus the sum of memory capacities is $O(n)$ words for fixed $h,\delta$. Initially each edge record is placed on one machine, and every placement fitting these local capacities is allowed. Other mutable memory is initially blank. Each machine knows $n,p(n),h$ and its own index; fixed model parameters are part of the program.
--
--   Each synchronous round allows arbitrary finite local computation within that memory and communication with arbitrary other machines. Each machine sends at most $K_h\lceil n^\delta\rceil$ words in total and receives at most that many; words may encode arbitrary information rather than whole graph records. Recipient addresses count as part of the communicated data. The algorithm must respect both send and receive bounds on every promised input and every random tape. Messages arrive before the next round. Local computation must terminate but has no time bound. Machines have private independent fair random bits and may additionally use a common read-only fair random tape; random bits retained for later use occupy memory. There is no further advice or oracle.
--
--   All machines execute one finite program with their indices as input. The program is uniform over $n,h$; it can depend on the fixed exponent. It suffices to quantify over rational $\delta\in(0,1)$, so all machine counts and capacity bounds are effectively specified: any fixed smaller real exponent is dominated by a rational exponent below one, and a lower bound for every rational exponent covers it. Constants in the resource bounds may depend on the program and fixed confidence parameter, but not on the input or placement.
--
--   Machine one must eventually output ONE or TWO. On every promised input and placement, the output must be correct with probability at least $1-n^{-h}$, jointly over all random bits. No machine may exceed the resource bounds even on a tape leading to an incorrect answer. Let $T_A(n,h)$ be the supremum of the number of synchronous rounds until this output, over all promised inputs with exactly $n$ vertices, all initial placements and all random tapes. Eligible algorithms have finite $T_A(n,h)$ for each $n,h$. The target is a worst-case round bound, not expected time.
--
--   High probability means that every fixed positive integer $h$ can be requested as an input parameter; integer parameters also imply every fixed real failure exponent. The lower-bound constants may depend on $h,\delta,A$. No component-stability, comparison-only or indivisible-record restriction is imposed. In particular, graph distance does not bound the distance a message can travel between machines.
--
--   The word-width coefficient B(h) is specified by one computable rule, since the finite program can observe the word width and receives no advice. Each edge initially occupies two words with its one-based endpoint labels. A message consists of one address word and a finite sequence of payload words. The receiver can identify the sender and the message boundaries. Between rounds it keeps a prefix of resident words of its choice; incoming frames follow in sender order, with each sender’s messages in send order. During a round, queued outgoing words occupy part of the same local capacity. A common random bit may be read at an index represented by resident words; every private draw is fresh.
--
--   Give a complete mathematically correct Lean-checked proof of the universal logarithmic lower bound or of its full negation. A uniform $o(\log n)$-round algorithm for one fixed $\delta<1$, with the stated correctness and space bounds for every fixed confidence parameter, suffices to refute it. The literal negation can also be witnessed by failure of the eventual lower bound along an unbounded subsequence; a refutation need not be little-o at every size. A bound only for restricted encodings, component-stable algorithms, geometric embeddings or larger total memory does not prove the stated conjecture.
-- source:
--   TCS-6505, One-cycle versus two-cycles conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6505. Junhao Gan, Anthony Wirth, and Zhuo Zhang \(O(1)\)-Round MPC Algorithms for Multi-Dimensional Grid Graph Connectivity, Euclidean MST and DBSCAN, Introduction, p. 7:2: precise 2-CYCLE conjecture https://doi.org/10.4230/LIPIcs.ICDT.2025.7. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/MPCWords.lean (AtlasA.MPCWords.TCS6505).

import Definitions.hex_2f.hex_55.Def_TCS500_A_Network

theorem TCS500.Atlas.TCS6505 :
    AtlasA.MPCWords.TCS6505 := by sorry
