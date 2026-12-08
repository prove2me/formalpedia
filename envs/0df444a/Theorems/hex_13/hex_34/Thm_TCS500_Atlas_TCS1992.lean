-- Prove2me | Theorems.hex_13.hex_34.Thm_TCS500_Atlas_TCS1992
-- name    : TCS500.Atlas.TCS1992
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:00.831961+00:00
-- url     : https://prove2.me/theorems/1334e7ba-e56d-5f66-9b8a-f6dd00613b5e
-- title:
--   Decidability of Presburger arithmetic with primes (TCS-1992)
-- statement:
--   Is the full first-order theory of the fixed structure
--
--   $$
--   \mathcal Z_{\mathrm{Pr}}=(\mathbb Z;0,1,+,-,<,\mathrm{Pr})
--   $$
--
--    decidable, where $\mathrm{Pr}(n)$ means that $n\ge2$ is a positive prime? Equivalently, does there exist one deterministic Turing machine which halts on every finite encoded sentence $\varphi$ of this language and returns YES exactly when $\mathcal Z_{\mathrm{Pr}}\models\varphi$? The question is unconditional and permits arbitrary finite first-order quantifier alternation.
--
--   All variables range over the standard integers $\mathbb Z$. The symbols $0,1,+,-,<$ denote their usual constants, addition, unary negation and strict order. The predicate $\mathrm{Pr}$ is false for negative integers, zero and one; for $n\ge2$, it is true exactly when the only positive divisors of $n$ are $1$ and $n$. This defines the intended predicate in the mathematical metatheory; multiplication and variable divisibility are not additional symbols of the input language. Terms are variables, integer numerals, sums and negatives. Atoms are term equality, strict inequality and $\mathrm{Pr}(t)$; formulas use the ordinary Boolean connectives and individual-variable $\exists,\forall$. A sentence has no free variables. Arbitrary signed integer numerals and multiplication by a specified integer coefficient are harmless abbreviations for expressions in this language, not products of two variables. Inputs are explicit finite syntax trees with variable identifiers and numerals encoded in binary. Malformed encodings may be rejected. The machine is uniform over all formula lengths, variable counts and alternation depths, with no prescribed resource bound, randomness or oracle. It must give exact truth in this one intended structure, rather than satisfiability over arbitrary structures or provability from an unspecified axiom set. There is no numerical tolerance. Removing the definable unary-negation symbol does not change decidability: its graph is $x+y=0$.
--
--   Provide a complete Lean proof that such a total computable truth classifier exists, or that none exists. A positive proof must formalize finite syntax, satisfaction in the standard integer structure, the algorithm, termination on every sentence and correctness in both truth directions. A negative proof must establish noncomputability of this exact full theory. A result conditional on an unproved number-theoretic hypothesis must discharge that hypothesis to meet the unconditional criterion. Deciding a quantifier-restricted fragment or testing the primality of a supplied integer does not cover the target. No Lean formalization is supplied by this editorial review.
-- source:
--   TCS-1992, Decidability of Presburger arithmetic with primes, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-1992. Chistikov, Dmitry An Introduction to the Theory of Linear Integer Arithmetic (Invited Paper), §1 integer-domain convention; concluding paragraph p. 1:29, positive-prime predicate and explicit open question. https://doi.org/10.4230/LIPIcs.FSTTCS.2024.1. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Logic.lean (AtlasA.TCS1992).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS1992 :
    AtlasA.TCS1992 := by sorry
