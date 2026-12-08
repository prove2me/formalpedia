-- Prove2me | Theorems.hex_20.hex_84.Thm_TCS500_Atlas_TCS6635
-- name    : TCS500.Atlas.TCS6635
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:35.111636+00:00
-- url     : https://prove2.me/theorems/2084a78c-7719-5679-bbaa-1f864928f9e1
-- title:
--   Finite-domain promise CSP dichotomy (TCS-6635)
-- statement:
--   For every fixed pair of finite relational structures $A,B$ of the same finite signature, with nonempty domains and a homomorphism $A\to B$, is the decision promise problem $\operatorname{PCSP}(A,B)$ either solvable by a uniform deterministic polynomial-time algorithm or NP-hard under deterministic polynomial-time many-one promise reductions? Its yes instances are the finite structures $I$ with $I\to A$; its no instances are those with $I\not\to B$. The quantifier ranges over all finite signatures and template pairs. The algorithm or hardness reduction, including its polynomial bound, may depend on the fixed pair.
--
--   A signature is an ordered finite list $R_1,\ldots,R_s$, where $s\geq0$ and each symbol has a fixed positive integer arity $r_i$. A finite structure $D$ for this signature has a finite domain and relations $R_i^D\subseteq D^{r_i}$. The templates have domains $A=\{1,\ldots,a\}$, $B=\{1,\ldots,b\}$ for positive integers $a,b$; their relation tables are fixed, not part of the varying input. Different template domains are allowed. For two structures of the same signature, a homomorphism $h:D\to E$ is a map of domains satisfying
--
--
--   $$
--   \forall i\;\forall(v_1,\ldots,v_{r_i})\in R_i^D:\ (h(v_1),\ldots,h(v_{r_i}))\in R_i^E.
--   $$
--
--
--   Write $D\to E$ if such a map exists, and $D\not\to E$ if none exists. Homomorphisms need not be injective. Empty relations and repeated coordinates in a tuple are allowed.
--
--   An input structure $I$ has domain $\{1,\ldots,n\}$, with $n\geq0$, and explicitly listed relation tuples. Fix the following binary encoding. Write $n$ as the unary prefix $1^n0$. In signature order, write the number $t_i$ of listed tuples of relation $i$ as $1^{t_i}0$, followed by its tuples in their listed order. Encode each coordinate $v$ by $1^{|w|}0w$, where $w$ is the binary expansion of $v$ without leading zeros and $1\leq v\leq n$. Each tuple has exactly $r_i$ coordinates. Duplicate tuples are permitted in the encoding and denote the same relation member; their bits still count. The input ends after the last relation list, with no trailing bits. Thus $L$, the length of the entire encoding, accounts for the domain as well as all constraints. The empty-domain structure is valid only with all lists empty and is a yes instance. Any encoding polynomial-time equivalent to this explicit representation gives the same question.
--
--   For a fixed pair, define $Y_{A,B}=\{I:I\to A\}$ and $N_{A,B}=\{I:I\not\to B\}$. The assumption $A\to B$ makes these sets disjoint. A valid decision algorithm accepts every input in $Y_{A,B}$ and rejects every input in $N_{A,B}$. It may give either answer when $I\to B$ but $I\not\to A$. Polynomial time means a single deterministic multitape Turing machine with a finite program, no advice or oracle, halting on every binary input of length $L$ within $C(L+1)^k$ steps for some fixed positive integers $C,k$. It returns reject on malformed encodings; even instances outside the promise must obey the time bound. Reading, writing and manipulating bits all count. The constants and machine may depend on $A,B$ and their signature, but not on $I$.
--
--   NP-hardness here means that one uniform deterministic polynomial-time map sends every 3-CNF formula $\varphi$ to a valid input structure $I_\varphi$ and satisfies
--
--
--   $$
--   \varphi\text{ satisfiable}\Rightarrow I_\varphi\to A,\qquad
--   \varphi\text{ unsatisfiable}\Rightarrow I_\varphi\not\to B.
--   $$
--
--
--   A 3-CNF formula is a finite conjunction of clauses, each the disjunction of three signed Boolean variables; repeated variables and literals are allowed. For definiteness, encode its number of clauses in unary followed by three literals per clause, each a sign bit and a positive variable index encoded by the same length-prefixed binary convention as coordinates above. A positive literal is true when its variable is 1, and a negative literal when its variable is 0. The reduction's bound is polynomial in the entire formula encoding, including the time and bits needed to output $I_\varphi$. Malformed formula encodings may map to the empty input structure. Both satisfiable and unsatisfiable formulas must map into the promise.
--
--   The question is the inclusive disjunction of these two possibilities for each fixed pair; it assumes neither $\mathrm{P}\ne\mathrm{NP}$ nor that the alternatives are disjoint. It does not request an algorithm that, given template tables, identifies the alternative, nor a common polynomial bound over all pairs. Producing a $B$-valued homomorphism on every input promised to map to $A$ is the separate search task. Counting assignments, weighted objectives, allowing a fraction of violated constraints and robustness to broken promises are not part of this decision problem.
--
--   Give a complete, mathematically correct proof checked in Lean of the stated dichotomy for every fixed finite pair, or of its logical negation. A negative answer must establish a fixed finite signature and pair $A\to B$ whose decision promise problem admits neither any qualifying deterministic polynomial-time decider nor any qualifying polynomial-time many-one reduction from 3-SAT. Both failures must be proved; a presently unclassified pair is not a counterexample. The positive answer need not effectively classify templates, but must establish the full quantified disjunction without an unproved complexity assumption. A dichotomy only for a restricted family, a conditional general classification, or a theorem only about the search task does not settle this target.
-- source:
--   TCS-6635, Finite-domain promise CSP dichotomy, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6635. Andrei Krokhin; Jakub Opršal An invitation to the promise constraint satisfaction problem, Version 1, 29 August 2022, sole arXiv revision on 14 September 2026. Full §1 pp. 1–4, Definition 2.3 and Examples 2.5–2.6 p. 5 checked. ACM SIGLOG News 9(3), pp. 30–59, DOI 10.1145/3559736.3559740; bibliographic entry also checked in the ICALP 2026 article. https://arxiv.org/abs/2208.13538v1. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Relational.lean (TCS500.Full.D.pcspDichotomy).

import Definitions.hex_37.hex_3c.Def_TCS500_D_Logic

theorem TCS500.Atlas.TCS6635 :
    TCS500.Full.D.pcspDichotomy := by sorry
