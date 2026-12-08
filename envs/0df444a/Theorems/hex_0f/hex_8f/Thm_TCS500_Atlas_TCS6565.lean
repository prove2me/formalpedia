-- Prove2me | Theorems.hex_0f.hex_8f.Thm_TCS500_Atlas_TCS6565
-- name    : TCS500.Atlas.TCS6565
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:22.170583+00:00
-- url     : https://prove2.me/theorems/0f8f47e2-7333-5288-bc6c-c56401c04eb5
-- title:
--   Positivity problem for linear recurrences (TCS-6565)
-- statement:
--   Does there exist a Turing machine that, on every input consisting of an integer $d\ge 1$, integer initial values $u_{0},\ldots ,u_{d- 1}$, and integer coefficients $a_{0},\ldots ,a_{d- 1}$, halts and decides whether $u_{n}\ge 0$ for every $n\ge 0$, where $u_{n+d}=\sum _{i=0}^{d- 1}a_{i} u_{n+i}$? The order d is part of the input and has no fixed upper bound.
--
--   All integers are given exactly in signed binary, and the coefficient and initial-value lists are explicit. The recurrence is homogeneous and its coefficients are constant in n. The requested property includes every term from $u_{0}$ onward and allows zero terms. Coefficients may be zero, including $a_{0}$; the decision procedure must accept these inputs as well. No promise of distinct characteristic roots, reversibility, eventual nonnegativity, or bounded order is imposed. The recurrence supplied need not be of minimal order. Computation uses the ordinary Turing model, with no real-number or number-theoretic oracle. No polynomial-time or other specified running-time bound is required, but the machine must halt for both possible answers. A simple sequence has a minimal characteristic polynomial with no repeated complex roots. Use the [explicit encoding convention](https://vaclavrozhon.github.io/atlas/definitions.html#encoding).
--
--   Prove that nonnegativity of every term is decidable for integer linear recurrences of arbitrary input order, by a machine halting on both positive and negative instances, or prove that this decision problem is undecidable. The property is $u_{n}\ge 0$ for all $n\ge 0$, including the initial values.
-- source:
--   TCS-6565, Positivity problem for linear recurrences, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6565. Piotr Bacik; Toghrul Karimov; Florian Luca; Joris Nieuwveld; Joël Ouaknine; David Purser; James Worrell A Survey of the Skolem and Positivity Problems for Linear Recurrence Sequences, Manuscript dated 26 July 2026; §1, §7 Problems 44–45 and Theorem 52, §8.4 concrete positivity example https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26abs.html. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Logic.lean (AtlasA.TCS6565).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS6565 :
    AtlasA.TCS6565 := by sorry
