-- Prove2me | Theorems.hex_3d.hex_a3.Thm_TCS500_Atlas_TCS0524
-- name    : TCS500.Atlas.TCS0524
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:48:57.49939+00:00
-- url     : https://prove2.me/theorems/3da3968e-b42c-5efc-aa5a-08ddaba60048
-- title:
--   LOCAL coloring below square-root degree dependence (TCS-0524)
-- statement:
--   Do there exist a real constant $\varepsilon\in(0,1/2)$, one uniform deterministic LOCAL algorithm $A$, and a constant $C>0$ such that, for every integer $n\ge1$, every supplied integer degree bound $\Delta\ge2$, and every finite simple undirected $n$-vertex graph of maximum degree at most $\Delta$, the algorithm produces a proper vertex coloring with colors in $\{1,\ldots,\Delta+1\}$ within
--
--
--   $$
--
--   C\bigl(\Delta^{1/2-\varepsilon}+\log^*n\bigr)
--
--   $$
--
--
--   synchronous communication rounds? The guarantee must hold for every assignment of distinct identifiers from $\{1,\ldots,n^2\}$ and every local port numbering. All vertices know $n$ and $\Delta$; the same $\varepsilon,A,C$ must work for all these inputs.
--
--   The network is exactly the input graph. Graphs may be disconnected and may have isolated vertices, but have no loops, parallel edges, weights or additional structural promises. A supplied $\Delta$ is any upper bound on all degrees, not necessarily the exact maximum. Proper coloring means that every vertex outputs one allowed color and the two endpoints of each edge output different colors. There is no demand that all colors be used.
--
--   Each vertex runs the same finite deterministic program, initially knowing its own identifier, its degree, the local names of its incident ports, and $n,\Delta$. Port names bijectively number the incident edges at each vertex; names at opposite ends need not agree. The identifier range $\{1,\ldots,n^2\}$ fixes the polynomial-ID convention explicitly. Identifiers may be assigned adversarially and may be used arithmetically; no order-invariance restriction is imposed. The initial state contains no global graph description, advice or preprocessing result.
--
--   In one synchronous LOCAL round, each vertex sends an arbitrary finite binary message along each incident edge, possibly a different message to each neighbor, and then receives all messages sent to it in that round. Local computation and memory are unbounded, but the program must complete its local steps and eventually output at every vertex. There is no bandwidth restriction, randomness, shared random tape or communication along nonedges. Initially exchanging neighbor identifiers, if needed, costs at most one round and is absorbed by the requested bound. Once all vertices have output, the coloring is final. Elapsed rounds to the last output are counted, rather than total messages, local work or average node time.
--
--   The function $\log^*n$ counts successive base-two logarithms until the value is at most one. The fixed constant $\varepsilon$ is chosen before all graph parameters. It is not an accuracy input; the task does not demand one algorithm for every requested saving. A saving that tends to zero as $n$ or $\Delta$ grows is insufficient. Constants hidden in the guarantee cannot depend on graph size, degree bound, port numbering or identifiers.
--
--   The target retains only an additive iterated-logarithmic dependence on graph size. A bound polynomial in $\log n$, even if independent of $\Delta$, does not establish it in all degree regimes. This is vertex coloring in deterministic LOCAL; results for edge coloring, randomized algorithms, special graph families or massively parallel computation have different guarantees.
--
--   Give a complete Lean-checked proof of an algorithm and some fixed $\varepsilon>0$ meeting the stated uniform round bound, or of the logical negation of this existence statement. The improvement may be arbitrarily small but must be one positive constant independent of both $n$ and $\Delta$. A negative answer must rule out every positive constant exponent saving in the stated model. Improving a logarithmic factor while retaining degree exponent $1/2$, or allowing the saving to tend to zero with input size, does not meet the target. There is no prescribed minimum saving and no numerical $1/100$ answer tolerance for this proposition.
-- source:
--   TCS-0524, LOCAL coloring below square-root degree dependence, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0524. Jukka Suomela Open problems related to locality in distributed graph algorithms, Updated 23 February 2026; vertex coloring https://jukkasuomela.fi/open/#local. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Network.lean (AtlasA.TCS0524).

import Definitions.hex_2f.hex_55.Def_TCS500_A_Network

theorem TCS500.Atlas.TCS0524 :
    AtlasA.TCS0524 := by sorry
