-- Prove2me | Theorems.hex_00.hex_d4.Thm_TCS500_Atlas_TCS4786
-- name    : TCS500.Atlas.TCS4786
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:26.462358+00:00
-- url     : https://prove2.me/theorems/00d468e3-3746-56e1-af34-402f3ffe8617
-- title:
--   Minimum Circuit Size Problem (TCS-4786)
-- statement:
--   Is the Minimum Circuit Size Problem (MCSP), with a complete truth table as input, NP-complete under uniform deterministic polynomial-time many-one reductions? Equivalently, does there exist one deterministic polynomial-time function $g$ such that
--
--
--   $$
--   \forall x\in\{0,1\}^{*},\qquad x\in\mathrm{SAT}\ \Longleftrightarrow\ g(x)\in\mathrm{MCSP}?
--   $$
--
--
--   Use the exact circuit model and language below. The target is unconditional and unrelativized. A reduction may not use random bits, advice, an oracle, a gap promise, a partial truth table or an implicitly represented truth table.
--
--   Use the [Boolean circuit convention](https://vaclavrozhon.github.io/atlas/definitions.html#boolean-circuits) $\mathrm{DM}$: binary AND/OR and unary NOT, with one output and free input wires, constant sources and wires. Every operation gate, including NOT, counts. The minimum size is $\operatorname{CC}_{\mathrm{DM}}(f)$. This is the source's total-gate $R$ measure; it is not a binary-gate-only measure or the full $B_2$ basis. Exact thresholds below use this convention.
--
--   The truth table $t\in\{0,1\}^{N}$, where $N=2^n$, lists the values of a total function $f_t:\{0,1\}^n\to\{0,1\}$ in lexicographic input order. A well-formed instance is $(t,s)$, with integer $0\le s\le N$ written in binary. It is a yes-instance exactly when $\operatorname{CC}_{\mathrm{DM}}(f_t)\le s$. To fix a binary language, encode a pair as $1^{|t|}0t\operatorname{bin}(s)$, with no leading zeros in $\operatorname{bin}(s)$, except that zero is encoded as the single bit 0. Strings failing this syntax, the power-of-two length requirement, $n\ge1$, or the threshold bound are no-instances. The input length is $2N+1+O(\log(N+1))$, so polynomial time is measured in the full truth-table length, not merely in the number $n$ of variables. The redundant unary length prefix is only a fixed efficiently decodable pair encoding.
--
--   Constants have been made explicit to remove a convention left implicit in the source. For a nonconstant function, constant inputs can be eliminated gate by gate without increasing size, so allowing them does not change its optimum. For the two constant functions the answer follows directly from the specified convention. No claim that all Boolean bases preserve exact optimum sizes is needed.
--
--   Use the shared definitions of [polynomial-time many-one reductions](https://vaclavrozhon.github.io/atlas/definitions.html#reductions) and [SAT](https://vaclavrozhon.github.io/atlas/definitions.html#sat), with uniform deterministic bit computation and one explicitly written target instance. SAT uses a fixed ordinary explicit binary formula encoding, with malformed inputs rejected. Polynomially interconvertible ordinary formula encodings preserve this reduction question.
--
--   Use [NP](https://vaclavrozhon.github.io/atlas/definitions.html#p-np) and [NP-hardness and completeness](https://vaclavrozhon.github.io/atlas/definitions.html#reductions) in their shared senses. MCSP is in NP: a circuit with at most $s\le N$ gates has an explicit topologically ordered description of $O(N\log(N+1))$ bits, and evaluating it on all $N$ assignments checks the entire table in polynomial time. Thus the displayed SAT reduction suffices, by SAT's NP-completeness, and its nonexistence would refute NP-completeness under this reduction convention.
--
--   For context only, use the shared definitions of [P](https://vaclavrozhon.github.io/atlas/definitions.html#p-np) and [BPP](https://vaclavrozhon.github.io/atlas/definitions.html#randomization). The source also asks whether MCSP might lie in BPP. That is a separate proposition, not the logical negation of NP-hardness: the two possibilities are not an unconditional exhaustive or disjoint classification.
--
--   Give a complete Lean-checked proof or refutation of the existence of the displayed SAT-to-MCSP reduction. A positive answer must specify a uniform deterministic reduction, prove its polynomial running time and output length, and prove the yes/no equivalence for every input using the exact total truth-table and gate-count conventions above. A negative answer must prove that every deterministic polynomial-time candidate reduction fails on some input. A conditional theorem, an oracle-relative theorem, hardness under randomized or quasipolynomial-time reductions, a lower bound for a restricted proof system, or hardness of a partial, implicit or gap variant does not alone meet this criterion. No additive numerical tolerance applies to this exact language-reduction statement.
-- source:
--   TCS-4786, Minimum Circuit Size Problem, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-4786. Russell Impagliazzo; Valentine Kabanets; Ilya Volkovich Synergy Between Circuit Obfuscation and Circuit Minimization, APPROX/RANDOM 2023, LIPIcs 275, 31:1–31:20; §1, PDF pp.2–3: full truth-table input, threshold at most its length, membership in NP and the explicit NP-hardness/BPP questions. https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.APPROX/RANDOM.2023.31. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Circuits.lean (AtlasA.TCS4786).

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations

theorem TCS500.Atlas.TCS4786 :
    AtlasA.TCS4786 := by sorry
