-- Prove2me | solution 1 for QuantumMetrologyGeometry.spectral_asymmetry_monotone_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:24:16.199434+00:00
-- url     : https://prove2.me/submissions/a13525ab-c9fa-43e7-88f3-fa08694053e4

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Ring.Int
import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q
open QuantumMetrologyGeometry

theorem solution (pmin pmax pj pk : Int)
    (hp0 : 0 ≤ pmin) (h1 : pmin ≤ pj) (h2 : pj ≤ pmax) (h3 : pmin ≤ pk) (h4 : pk ≤ pmax) :
    intAbs (pj - pk) * (pmax + pmin) ≤ (pmax - pmin) * (pj + pk) := by
  unfold intAbs
  split
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h2)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h2)]
