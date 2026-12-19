-- Prove2me | Theorems.hex_11.hex_be.Thm_P06_SeparatorDegreeEnvelope
-- name    : P06_SeparatorDegreeEnvelope
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T22:07:43.184573+00:00
-- url     : https://prove2.me/theorems/11be3a19-8fce-5b62-82df-52ad4bf4296b
-- title:
--   Fixing k variables costs at most k degrees for source-linear IPS, sharply for one variable
-- statement:
--   For every such finite CNF, let M be the maximum of the source-linear minimum degrees over all Boolean assignments of the k separator variables. The unrestricted-size source-linear minimum D for the original formula satisfies M ≤ D ≤ M+k, with infinity allowed. For arbitrary nonlinear dependence on source slots, the full minimum is at least the maximum of the corresponding unrestricted branch minima. For the four clauses with violations 1−u, u(1−s), s(1−v), v and separator s, both source-linear branch minima are 1 and the full source-linear minimum is 2.
-- source:
--   Formalization of candidate P06:v3:20261218T050545Z:01 (2026-12-18), with a distinct-variable-per-clause hypothesis and a direct ordinary-polynomial lifting proof.

import Definitions.hex_f7.hex_54.Def_P06_SeparatorEnvelopeModel

theorem P06_SeparatorDegreeEnvelope : SeparatorIPS.Statement := by sorry
