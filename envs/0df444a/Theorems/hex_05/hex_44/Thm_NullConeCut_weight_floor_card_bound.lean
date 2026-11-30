-- Prove2me | Theorems.hex_05.hex_44.Thm_NullConeCut_weight_floor_card_bound
-- name    : NullConeCut.weight_floor_card_bound
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T00:48:09.318356+00:00
-- url     : https://prove2.me/theorems/05440a51-b12b-44c2-85ac-d715c3e14594
-- title:
--   Rank estimate from a positive floor on finite cut weights
-- statement:
--   On a finite cut, if each weight is at least $c>0$ and the sum is bounded by $B$, then $c$ times the cardinality is at most the sum and the cardinality is at most $B/c$.
-- source:
--   Patrick Dugan / MathCan, finite-sum weight-floor argument, extended from scaled integer weights to real weights on arbitrary finite cuts. This form also applies to Candler’s signed-bound argument. https://github.com/patrickdugan/MathCan/pull/284

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

theorem NullConeCut.weight_floor_card_bound {ι : Type*} (P : Finset ι) (w : ι → ℝ) {c B : ℝ}
    (hc : 0 < c) (floor : ∀ i ∈ P, c ≤ w i) (budget : ∑ i ∈ P, w i ≤ B) :
    (P.card : ℝ) * c ≤ ∑ i ∈ P, w i ∧ (P.card : ℝ) ≤ B / c := by sorry
