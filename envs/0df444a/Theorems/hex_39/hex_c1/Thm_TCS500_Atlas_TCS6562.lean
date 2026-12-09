-- Prove2me | Theorems.hex_39.hex_c1.Thm_TCS500_Atlas_TCS6562
-- name    : TCS500.Atlas.TCS6562
-- status  : Disproved
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:22.391321+00:00
-- url     : https://prove2.me/theorems/39c151d2-7477-5be8-89e8-60e4f04d405c
-- title:
--   Word equations with linear length constraints (TCS-6562)
-- statement:
--   Is there a deterministic Turing machine which halts on every input consisting of a finite alphabet $\Sigma$, a finite system of word equations $U_i=V_i$ and a finite conjunction of integer linear equalities and inequalities on variable lengths, and answers YES exactly when they admit a simultaneous solution in the free monoid $\Sigma^*$? The alphabet, equations, variables and arithmetic coefficients are all part of the input. No bound on the running time is prescribed.
--
--   The alphabet $\Sigma$ is a finite nonempty set of constant letters. The finite set of variables $X=\{X_1,\ldots,X_k\}$ is disjoint from $\Sigma$; $k$ may be zero. Each side $U_i,V_i$ is an explicitly written finite word over $\Sigma\cup X$, including the empty word. A substitution $\sigma:X\to\Sigma^*$ assigns one finite word to each variable and extends by concatenation while fixing each constant letter. Every occurrence of a variable receives the same word, and empty substitutions are allowed. Each equation requires literal equality $\sigma(U_i)=\sigma(V_i)$. The length $|w|$ of a word is its number of letters. Each arithmetic atom has the form $\sum_{j=1}^{k}a_j|\sigma(X_j)|\le b$ or $\sum_{j=1}^{k}a_j|\sigma(X_j)|=b$, with signed binary integer coefficients and constants. Every supplied atom must hold for the same substitution as every equation. Empty lists of equations or constraints are allowed and mean the empty conjunction. Alphabet and variable symbols have finite identifiers; equation sides are explicit lists and arithmetic atoms are explicit coefficient lists. Nothing is given as a circuit or a compressed word. The machine is one uniform program over all input sizes, alphabet sizes, variable counts, equation counts and coefficient values; it halts on both positive and negative instances. Malformed inputs may be rejected. Only existential choice of the substituted words is involved. There is no variable-times-variable product of lengths, individual-letter count, regular-language predicate, string-to-integer conversion or universal string quantifier. Nonempty-variable requirements are expressible by $-|\sigma(X_j)|\le-1$, but they are not imposed unless present in the input. This is exact satisfiability, with no random error, oracle, numerical tolerance or complexity bound.
--
--   Provide a complete Lean proof that a total computable YES/NO procedure exists for exactly the encoded input class above, or that no such procedure exists. A positive answer must verify termination on every input and equivalence of YES with existence of one simultaneous substitution satisfying all word and arithmetic constraints. It need not output a substitution or satisfy a time bound. A negative answer must prove noncomputability for this length-only existential conjunction problem; a result using extra predicates, stronger quantification, or a failure of one particular procedure does not suffice. Acceptance is exact and has no numerical tolerance. This editorial audit does not supply a Lean formalization.
-- source:
--   TCS-6562, Word equations with linear length constraints, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6562. Laura Ciobanu Word equations, constraints, and formal languages, DLT 2024 survey, author v1 dated 4 June 2024; §2, definition and Example 1; pp. 2–3 distinguish total length from exponent-sum and Parikh constraints. https://arxiv.org/abs/2406.02160v1. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Logic.lean (AtlasA.TCS6562).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS6562 :
    AtlasA.TCS6562 := by sorry
