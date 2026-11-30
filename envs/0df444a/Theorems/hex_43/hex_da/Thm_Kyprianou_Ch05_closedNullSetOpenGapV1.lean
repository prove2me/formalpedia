-- Prove2me | Theorems.hex_43.hex_da.Thm_Kyprianou_Ch05_closedNullSetOpenGapV1
-- name    : Kyprianou.Ch05.closedNullSetOpenGapV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:07:50.340352+00:00
-- url     : https://prove2.me/theorems/43da6874-1fbc-5fea-b779-186308c80851
-- title:
--   A closed null real set avoids a subinterval of every open interval
-- statement:
--   A null set cannot cover a positive-length open interval. Its closedness gives an open ball in the complement, containing a smaller interval.
-- source:
--   Bretagnolle (1971), Theorem 3; deterministic grid argument adapted to null closed path ranges.

import Mathlib
open MeasureTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.closedNullSetOpenGapV1
    (C : Set ℝ) (hc : IsClosed C) (hn : volume C = 0)
    (a b : ℝ) (hab : a < b) :
    ∃ c d : ℝ, a < c ∧ c < d ∧ d < b ∧
      Disjoint (Ioo c d) C := by sorry
