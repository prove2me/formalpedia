-- Prove2me | Theorems.hex_25.hex_27.Thm_TCS500_Atlas_TCS1807
-- name    : TCS500.Atlas.TCS1807
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:06.171233+00:00
-- url     : https://prove2.me/theorems/25270505-c0f9-5cdd-b8ee-89a27c79a1d3
-- title:
--   Dichotomy for finite-domain restricted CSPs (TCS-1807)
-- statement:
--   Assume $\mathrm{P}\ne\mathrm{NP}$. For every finite relational signature $\tau$, every finite $\tau$-structure $A$, and every possibly infinite $\tau$-structure $B$ for which $\operatorname{CSP}(B)$ is decidable, must $\operatorname{RCSP}(A,B)$ be either polynomial-time solvable or NP-hard in the source’s completion sense? Explicitly, let
--
--
--   $$
--   \mathcal S_{A,B}=\{S\subseteq\{0,1\}^*:S\text{ is decidable and }S\cap\operatorname{CSP}(B)=\operatorname{CSP}(A)\cap\operatorname{CSP}(B)\}.
--   $$
--
--
--   Is it always true that
--
--
--   $$
--   \bigl(\exists S\in\mathcal S_{A,B}:S\in\mathrm{P}\bigr)\quad\lor\quad\bigl(\forall S\in\mathcal S_{A,B}:S\text{ is NP-hard}\bigr)?
--   $$
--
--
--   The input is a finite structure $X$ promised to map homomorphically to $B$; on that promise the decision is whether $X$ maps to $A$.
--
--   A finite relational signature $\tau$ is a finite list of relation symbols of positive integer arities. A $\tau$-structure $D$ has a domain and a relation $R^D\subseteq D^r$ for each $r$-ary symbol. The target $A$ is finite; the restriction $B$ may have an arbitrary infinite domain. A homomorphism $h:D\to E$ is a function preserving every relation tuple: $(d_1,\ldots,d_r)\in R^D$ implies $(h(d_1),\ldots,h(d_r))\in R^E$. Write $D\to E$ for existence of such a map. Maps need not be injective. Neither $A\to B$ nor $B\to A$ is assumed.
--
--   Input structures have domain $[n]$, $n\geq0$, and explicitly listed tuples for each relation. Encode $n$ in unary, then the relation lists in signature order with unary list lengths and binary coordinate indices. Let $N$ be the total bit length. Empty relations, repeated coordinates and isolated elements are allowed; repeated listed tuples are harmless. Define $\operatorname{CSP}(D)$ as the set of valid encodings of finite $X$ with $X\to D$. Invalid encodings do not belong to this set. Empty template domains may be included; their trivial boundary cases do not alter the question.
--
--   For each problem $A,B,\tau$ are fixed, and only $X$ is supplied. An input in $\operatorname{CSP}(B)$ must be accepted exactly when it lies in $\operatorname{CSP}(A)$; outside the promise either answer is allowed. A completion $S$ is a total decidable language with precisely this behaviour on the promise. Since $A$ is finite, $\operatorname{CSP}(A)$ is a decidable completion, so $\mathcal S_{A,B}$ is never empty. Decidability of $\operatorname{CSP}(B)$ is a hypothesis recovered from the source, not a polynomial-time promise-recognition assumption. No description, relation-table algorithm, homomorphism into $B$, or oracle for $B$ is supplied. Infinite restrictions are not limited to finitely presented or categorically specified structures.
--
--   A completion is in $\mathrm{P}$ if a deterministic multitape Turing machine accepts exactly it and halts on every string of length $N$ within $C(N+1)^k$ bit steps for fixed positive integers $C,k$. The machine and constants may depend on $A,B$. Decidable means a deterministic machine halts and decides membership, without any time bound. No uniform procedure for constructing these machines from templates, common polynomial exponent, advice or randomness is requested.
--
--   A language is in $\mathrm{NP}$ if membership has polynomially bounded certificates checkable in deterministic polynomial time. A language $S$ is NP-hard here under deterministic polynomial-time many-one reductions: for every $K\in\mathrm{NP}$, there is a total polynomial-time function $f_K$ with $x\in K$ if and only if $f_K(x)\in S$. Equivalently, it suffices to reduce Boolean three-clause satisfiability, where each clause has at most three literals. This is hardness of the total language $S$, not a claim that $S$ itself lies in NP.
--
--   The promise-hardness quantifiers are $\forall\text{ decidable completions }S\ \exists\text{ suitable reductions to }S$. Reductions may depend on $S$; no single reduction whose images always satisfy $X\to B$ is required by this definition. A uniform reduction landing inside the promise would suffice, but is not silently substituted for the source’s definition. Under $\mathrm{P}\ne\mathrm{NP}$ the two displayed alternatives are disjoint. If $\mathrm{P}=\mathrm{NP}$, the first alternative already holds for every finite $A$, since its ordinary CSP is in NP.
--
--   Give a complete mathematically correct proof checked in Lean, under the stated $\mathrm{P}\ne\mathrm{NP}$ hypothesis, that the displayed dichotomy holds for every permitted $A,B$, or that it fails. A negative answer must establish a fixed finite $A$ and a permitted possibly infinite $B$ such that no completion is in P and at least one decidable completion is not NP-hard under the stated reductions. A positive answer must cover every infinite restriction with decidable CSP, retaining the completion quantifiers. Proving only the already known finite-restriction case, treating an arbitrary input class that is not $\operatorname{CSP}(B)$, or disproving a stronger uniform hardness requirement does not settle this question. No additional unproved hypothesis may replace the explicitly stated separation assumption.
-- source:
--   TCS-1807, Dichotomy for finite-domain restricted CSPs, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-1807. Santiago Guzmán-Pro; Barnaby Martin Restricted CSPs and F-Free Digraph Algorithmics, ICALP 2025, article 158; §3 p. 158:7 defines decidable promises and hardness via all decidable completions; §4 Theorems 16 and 18; §10 p. 158:19 poses the question under P≠NP. https://doi.org/10.4230/LIPIcs.ICALP.2025.158. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Relational.lean (TCS500.Full.D.restrictedCsp).

import Definitions.hex_37.hex_3c.Def_TCS500_D_Logic

theorem TCS500.Atlas.TCS1807 :
    TCS500.Full.D.restrictedCsp := by sorry
