-- Prove2me | Theorems.hex_1c.hex_3c.Thm_TCS500_Atlas_TCS6675
-- name    : TCS500.Atlas.TCS6675
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:35.496301+00:00
-- url     : https://prove2.me/theorems/1c3c61f8-32c9-502b-8abc-06a481138f0d
-- title:
--   Search-to-decision equivalence for finite promise CSPs (TCS-6675)
-- statement:
--   For every fixed pair $(A,B)$ of finite nonempty relational structures over the same finite signature with $A\to B$, does polynomial-time solvability of the decision promise problem $\operatorname{PCSP}(A,B)$ imply polynomial-time solvability of its search version? Decision must accept every finite $X$ with $X\to A$ and reject every $X$ with $X\not\to B$. Search receives $X$ with the promise $X\to A$ and must output an explicit homomorphism $X\to B$. Both algorithms are deterministic and have polynomial worst-case running time on all inputs; the programs and polynomial bounds may depend on $A,B$.
--
--   A finite relational signature is a finite ordered list of relation symbols, each assigned a positive integer arity. A structure $D$ consists of a domain and, for each symbol $R$ of arity $r$, a relation $R^D\subseteq D^r$. A homomorphism $h:D\to E$ is a function satisfying
--
--
--   $$
--   (d_1,\ldots,d_r)\in R^D\ \Longrightarrow\ (h(d_1),\ldots,h(d_r))\in R^E
--   $$
--
--
--   for every relation and tuple. It need not be injective. The notation $D\to E$ asserts existence of such a map. Templates $A,B$, including their finite relation tables and a numbering of their domains, are fixed constants, not part of the input. No stronger assignment is supplied with an input.
--
--   The input structure $X$ has domain $[n]=\{1,\ldots,n\}$, with $n\geq0$, and explicitly listed relation tuples. Repeated coordinates and empty relations are allowed. Encode $n$ in unary, followed by the tuple lists in signature order with unary list lengths; each coordinate has $\lceil\log_2(n+1)\rceil$ bits. Let $N$ be the total bit length, which counts isolated variables. Duplicate listed tuples have no effect. A search output is the list of images of all $n$ elements in the fixed domain of $B$, or a failure symbol. The empty input has the empty homomorphism.
--
--   A decision algorithm returns one bit. If $X\not\to A$ but $X\to B$, either bit is permitted; this is the intermediate region of the promise. Since $A\to B$, no input simultaneously requires both answers. On search inputs outside the promise $X\to A$, any output is permitted, including failure. Both machines halt on every binary input within $C(N+1)^k$ steps for positive integers $C,k$; malformed strings may be rejected. Cost is measured on a deterministic multitape Turing machine, without advice, oracle or randomness.
--
--   The quantifier order is $\forall(A,B)\,[\exists D\text{ with the decision guarantee}\Rightarrow\exists S\text{ with the search guarantee}]$. Constants and exponents can depend on the fixed template. There is no required effective procedure that recognizes tractable templates or constructs $S$ from arbitrary $A,B,D$, no common exponent over templates, and no requirement that $S$ use $D$ as a black-box subroutine. The target is the tractability implication between the two fixed-template problems.
--
--   Give a complete mathematically correct proof checked in Lean of the implication for every fixed finite template pair, or of its logical negation. An affirmative proof must establish a search machine with the stated promised output and all-input polynomial bound whenever a qualifying decision machine exists. A negative proof must exhibit a fixed finite $A\to B$, prove its decision promise solvable in deterministic polynomial time, and prove that no deterministic polynomial-time promised search algorithm exists. Hardness of rounding all inputs accepted by a particular relaxation, undecidability when the template varies, or failure of a particular black-box reduction does not refute this statement. A conditional separation is partial progress and must retain its unproved hypothesis; the target itself is unconditional.
-- source:
--   TCS-6675, Search-to-decision equivalence for finite promise CSPs, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6675. Andrei Krokhin; Jakub Opršal An invitation to the promise constraint satisfaction problem, ACM SIGLOG News 9(3), 2022, 30–59; introduction and §2 distinguish fixed-template decision/search and discuss tractable intermediate CSPs. https://arxiv.org/abs/2208.13538v1. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Relational.lean (TCS500.Full.D.pcspSearch).

import Definitions.hex_37.hex_3c.Def_TCS500_D_Logic

theorem TCS500.Atlas.TCS6675 :
    TCS500.Full.D.pcspSearch := by sorry
