-- Prove2me | Theorems.hex_23.hex_0d.Thm_TCS500_Atlas_TCS7432
-- name    : TCS500.Atlas.TCS7432
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:55:16.43682+00:00
-- url     : https://prove2.me/theorems/230ddc79-3bf6-5413-aa0d-a334c5921e6f
-- title:
--   Satisfiability with two variables and one transitive relation (TCS-7432)
-- statement:
--   Is satisfiability decidable for first-order sentences with equality, only two reusable variable symbols, and one distinguished binary relation required to be transitive, when models may be finite or infinite?
--
--   The input is a finite sentence over a finite vocabulary of unary and binary relation symbols, one of which is distinguished as T. There are no function symbols, constants or counting quantifiers. Only x and y may appear as variables, but quantifiers can bind and reuse them at arbitrary nesting depth. All Boolean connectives and ordinary existential and universal quantifiers are permitted. Equality has its usual interpretation.
--
--   A model is any nonempty structure in which T satisfies: for all elements a,b,c, T(a,b) and T(b,c) imply T(a,c). This semantic restriction may use three elements even though the input sentence has two variables. Reflexivity, irreflexivity, antisymmetry and totality are not required. All other predicates are unrestricted. The question is whether a total Turing machine can decide existence of such a model for every input sentence; neither model size nor running time is bounded. An infinite model is a valid witness even if no finite model exists.
--
--   Give a complete Lean-checked decision algorithm for unrestricted satisfiability or prove undecidability. Deciding only existence of finite models, or only sentences with guarded existential witnesses, does not meet this target.
-- source:
--   TCS-7432, Satisfiability with two variables and one transitive relation, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7432. Ian Pratt-Hartmann The Finite Satisfiability Problem for Two-Variable, First-Order Logic with one Transitive Relation is Decidable, Abstract; Mathematical Logic Quarterly 64(3), 218–248. https://arxiv.org/abs/1707.05558. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Logic.lean (AtlasA.TCS7432).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS7432 :
    AtlasA.TCS7432 := by sorry
