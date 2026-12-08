-- Prove2me | Theorems.hex_26.hex_7a.Thm_TCS500_Atlas_TCS6006
-- name    : TCS500.Atlas.TCS6006
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:28.514352+00:00
-- url     : https://prove2.me/theorems/267aaf8f-5516-53cf-8815-26f67bf50808
-- title:
--   Is ARRIVAL solvable in polynomial time? (TCS-6006)
-- statement:
--   Does the deterministic decision problem $\mathrm{ARRIVAL}$ defined below belong to $\mathrm{P}$? Equivalently, is there one deterministic Turing algorithm and constants $K,c>0$ that, on every valid explicitly encoded switch graph of bit length $N$, decides whether its token reaches destination $d_1$ before $d_0$ within $K(N+1)^c$ bit steps? The two-destination termination condition and initial switch settings are part of the definition.
--
--   An instance is $I=(n,o,s_0,s_1)$, where $n\ge1$, the ordinary vertices are $V=[n]=\{1,\ldots,n\}$, $o\in V$ is the origin, and $d_0,d_1\notin V$ are two distinct destination symbols. Each successor table is a function $s_b:V\to V\cup\{d_0,d_1\}$, for $b\in\{0,1\}$. Thus every ordinary vertex has two labelled outgoing arcs, its even arc to $s_0(v)$ and its odd arc to $s_1(v)$. These successors may coincide, and self-loops are allowed. The destinations have no outgoing arcs. There are no other edges, weights or choices.
--
--   Require that from every ordinary vertex there is a directed path in this switch graph to at least one of the two destinations. A path may use either labelled arc at each vertex for the purpose of checking this condition. It need not follow the token dynamics. This condition is checkable by ordinary reverse graph reachability and guarantees that the actual token process eventually reaches a destination. It does not require that both destinations be reachable from every vertex.
--
--   Initially the token is at $x_0=o$, and every switch bit is zero: $b_0(v)=0$. If the current position $x_t$ is a destination, the process stops. Otherwise, writing $v=x_t$, set
--
--
--   $$
--   x_{t+1}=s_{b_t(v)}(v),\qquad b_{t+1}(v)=1-b_t(v),
--   $$
--
--
--   and leave all other bits unchanged. The successor is selected using the old bit before the bit is flipped. Consequently successive departures from a vertex alternate even, odd, even, odd, starting with even. There is a single token and no player, randomness or external control. The instance is YES if the first reached destination is $d_1$, and NO if it is $d_0$.
--
--   Encode $n,o$ and the two length-$n$ successor tables explicitly using binary integers, with distinguished codes for the two destinations. The input length is $\Theta(n\log(n+2))$ under this representation, up to fixed delimiters. A graph given by a succinct circuit, a binary multiplicity of initially placed tokens, or an exponentially long switch sequence is not part of this input model. The initial all-zero setting requires no additional table; any fixed initial setting could instead be represented by exchanging the corresponding two successor names.
--
--   For an ordinary language rather than a promise problem, reject malformed encodings and well-formed tables failing the reachability condition. Their validity can be checked in polynomial time, so this convention does not alter polynomial-time solvability on the valid instances. Membership in [P](https://vaclavrozhon.github.io/atlas/definitions.html#p-np) uses the shared uniform bit-cost convention. The program need only output the answer bit. It is not required to list, or simulate, the token's full trajectory.
--
--   Supply a complete Lean-checked proof that this language is in $\mathrm{P}$, or a complete Lean-checked proof that it is not. A positive answer must specify a uniform deterministic decision algorithm, prove correctness on every valid graph and polynomial worst-case bit complexity, and handle invalid encodings according to the stated convention. A negative answer must exclude all such polynomial-time decision algorithms; an exponential example for direct token simulation or for one particular algorithm is insufficient. Polynomial time only for a restricted graph class, subexponential time, a randomized algorithm without a deterministic conversion, and succinctly encoded variants do not answer the exact question. No numerical tolerance applies to the Boolean answer or the complexity bound.
-- source:
--   TCS-6006, Is ARRIVAL solvable in polynomial time?, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6006. Gärtner, Bernd; Haslebacher, Sebastian; Hoang, Hung P. A Subexponential Algorithm for ARRIVAL, ICALP 2021, article 69: full §2 instance definition and Algorithm 1, Lemmas 1–2, §2.1 switching-flow certificates, Theorem 13 and its runtime proof, and Theorem 14. The retained target uses the paper’s terminating two-destination model. https://doi.org/10.4230/LIPIcs.ICALP.2021.69. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Finite.lean (AtlasA.TCS6006).

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations

theorem TCS500.Atlas.TCS6006 :
    AtlasA.TCS6006 := by sorry
