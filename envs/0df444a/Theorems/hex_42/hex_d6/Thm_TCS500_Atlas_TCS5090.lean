-- Prove2me | Theorems.hex_42.hex_d6.Thm_TCS500_Atlas_TCS5090
-- name    : TCS500.Atlas.TCS5090
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:08.859614+00:00
-- url     : https://prove2.me/theorems/42d6f19c-64e9-5062-9ce2-c5bd9aa2001c
-- title:
--   One-way functions from hardness of learning P/poly (TCS-5090)
-- statement:
--   Does worst-case computational hardness of distribution-free PAC learning of polynomial-size Boolean circuits from random labeled examples imply the existence of one-way functions? Precisely, let $\mathsf{Learn}_{\mathrm{circ}}$ be the size-parameterized uniform learning assertion below, and let $\mathsf{OWF}$ mean the existence of an ordinary uniformly computable one-way function secure against every uniform probabilistic polynomial-time inverter. The target is
--
--   $$
--   \neg\mathsf{Learn}_{\mathrm{circ}}\ \Longrightarrow\ \mathsf{OWF}.
--   $$
--
--    Equivalently, would the nonexistence of all such one-way functions guarantee an efficient learner for every target circuit and every example distribution? Hardness here is the failure of efficient learning in the worst case over targets and distributions; no efficiently samplable distribution of hard target descriptions, depth promise on those descriptions, or hardness reduction from SAT is assumed.
--
--   Fix ordinary acyclic one-output Boolean circuits with two-input AND/OR gates, one-input NOT gates and constants, together with a standard effective binary encoding. For integers $n\ge1$, $s\ge n+1$, let $\mathcal C(n,s)$ be all functions $f:\{0,1\}^n\to\{0,1\}$ represented by such a circuit with at most $s$ input nodes and gates in total. Polynomial-size circuit families, with no uniform construction requirement across lengths, form $\mathrm{P/poly}$. The public bound $s$ exposes the source’s usual polynomial-in-target-size learning convention; the hidden target description is not an input to the learner.
--
--   $\mathsf{Learn}_{\mathrm{circ}}$ means that there exist one randomized classical Turing machine $A$ and one polynomial $p$ such that, for all $n,s$ as above, all integers $a,b\ge3$, all $f\in\mathcal C(n,s)$, and all probability distributions $D$ on $\{0,1\}^n$, the following holds. Given $1^n,1^s,1^a,1^b$ and access only to independent examples $(x,f(x))$, $x\sim D$, the machine runs for at most $p(n+s+a+b)$ steps on every execution and outputs a deterministic ordinary Boolean circuit $h$ with
--
--   $$
--   \Pr_{A,\,\text{examples}}\left[\Pr_{x\sim D}[h(x)\ne f(x)]\le1/a\right]\ge1-1/b.
--   $$
--
--    The outer randomness consists of the training draws and independent fair machine coins; the inner draw is fresh. Example requests, reading their bits, all computation and output bits count toward the bound. The hypothesis may have size larger than $s$, but its description and evaluation remain polynomially bounded by the learning time. It needs no further samples or access to $f$ when evaluated. It is not required to reconstruct the target circuit, identify a unique representation, or be a member of the size-$s$ class. This avoids imposing proper learning at the prescribed size. The learner has no membership queries, equivalence queries, nonuniform advice or code for sampling $D$. The example source supplies independent draws even for distributions with no short sampling program. Labels are noiseless values of one fixed target. Arbitrarily large inverse-error and inverse-failure parameters $a,b$ express ordinary PAC accuracy/confidence. Worst-case hardness is the logical negation of this uniform guarantee, not a lower bound against one particular learner or one restricted type of output.
--
--   $\mathsf{OWF}$ means that there exist a polynomial-time computable length function $\ell$ and one deterministic polynomial-time machine $F$ giving maps $F_n:\{0,1\}^n\to\{0,1\}^{\ell(n)}$, such that for every uniform randomized polynomial-time machine $I$ and every integer $k\ge1$, there is $N_{I,k}$ for which, for all $n\ge N_{I,k}$,
--
--   $$
--   \Pr_{x\sim U_n,\,I}\big[I(1^n,F_n(x))\in\{0,1\}^n\ \land\ F_n(I(1^n,F_n(x)))=F_n(x)\big]\le n^{-k}.
--   $$
--
--    In this display the inverter is run once and its returned string is reused in both tests. $U_n$ is the uniform distribution on $n$-bit strings, independent of inverter coins. Equivalently the event says that the one returned string is any length-$n$ preimage of $F_n(x)$, not necessarily $x$ itself. Invalid output is failure. Evaluation of the family is uniform in $n$, with no secret key, trapdoor or advice; $1^n$ tells the inverter the input length. Its running time is polynomial in $n$. The probability bound is negligible: it is eventually below every inverse power. This is the ordinary all-sufficiently-large-lengths strong one-way notion, not only security on infinitely many lengths. These uniformity and length conventions are made explicit because later learning characterizations use several different variants. No efficient transformation with a specified runtime overhead between witnesses is additionally requested; the target is the existential implication itself.
--
--   Prove the displayed implication in Lean, or prove its logical negation $\neg\mathsf{Learn}_{\mathrm{circ}}\land\neg\mathsf{OWF}$. A positive result must derive a single uniform one-way family with negligible inversion probability at all sufficiently large lengths from the stated unrestricted worst-case learning failure. It may equivalently prove a distribution-free learner from nonexistence of such families, but the learner must handle every target and distribution, not merely a samplable average or a special low-description-complexity promise. A result giving only an auxiliary-input primitive or infinitely-often security is a different conclusion unless its upgrade to the stated notion is proved. An oracle-relative separation or a limitation on a specified reduction method alone does not refute the ordinary implication. This is an existence question with exact logical quantifiers, not a numerical approximation problem.
-- source:
--   TCS-5090, One-way functions from hardness of learning P/poly, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-5090. Ninad Rajgopal; Rahul Santhanam On the Structure of Learnability Beyond P/Poly, APPROX/RANDOM 2021, LIPIcs 207, 46:1–46:23; p. 46:4 footnote 6 asks this implication, §1.1 specifies target-size efficiency, Appendix A.1 Definition A.1 gives worst-case distribution-free random-example PAC learning https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2021.46. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Learning.lean (Atlas500.B.tcs5090).

import Definitions.hex_45.hex_56.Def_TCS500_B_Learning

theorem TCS500.Atlas.TCS5090 :
    Atlas500.B.tcs5090 := by sorry
