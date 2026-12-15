-- Prove2me | Theorems.hex_13.hex_38.Thm_Noncomputability_Advances_rates_unique
-- name    : Noncomputability.Advances.rates_unique
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:21:29.725038+00:00
-- url     : https://prove2.me/theorems/1338e074-d395-574e-a4eb-0c2c2776f3e8
-- title:
--   All four regularized quantities depend only on the Choi description
-- statement:
--   Suppose two finite-dimensional channels $T,U$ have the same real rational unnormalized Choi description, including the two dimensions. Write $Q,P,C$ for the regularized quantum, private and classical capacities and $h_\infty$ for regularized minimum output entropy. Then
--
--   $$
--   Q(T)=Q(U),\quad P(T)=P(U),\quad
--   C(T)=C(U),\quad h_\infty(T)=h_\infty(U).
--   $$
--
--   These values therefore require no additional choice of environment or Kraus realization as an algorithm input.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section I, channel model, lines 102–151.

import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability

theorem Noncomputability.Advances.rates_unique {s : MatrixCode} {T U : Channel} (hT : Encodes s T) (hU : Encodes s U) :
    T.Q = U.Q ∧ T.P = U.P ∧ T.C = U.C ∧ T.hInf = U.hInf := by sorry
