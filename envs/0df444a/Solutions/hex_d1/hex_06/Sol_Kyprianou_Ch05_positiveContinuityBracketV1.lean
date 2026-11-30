-- Prove2me | solution 1 for Kyprianou.Ch05.positiveContinuityBracketV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:55:26.884738+00:00
-- url     : https://prove2.me/submissions/2271f9f0-88ca-418c-834c-83e0101a93aa

import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Pseudo.Defs
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Small-oscillation positive interval around a point. -/
theorem solution (g : Real → Real) (hg : ContinuousOn g (Ioi 0)) (x e : Real)
    (hx : 0 < x) (he : 0 < e) :
    ∃ a b : Real, 0 < a ∧ 0 < b ∧ a < x ∧ x < b ∧
      ∀ y ∈ Ioo a b, |g a-g y| < e ∧ |g b-g y| < e := by
  obtain ⟨d,hd,h⟩ := Metric.continuousWithinAt_iff.mp (hg x (show x ∈ Ioi 0 from hx))
    (e/2) (by positivity)
  let r := min (d/2) (x/2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrd : r < d := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrx : r < x := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨x-r,x+r,by linarith,by linarith,by linarith,by linarith,?_⟩
  intro y hy
  have hya : |y-x| < d := by
    rw [abs_lt]
    constructor <;> linarith [hy.1,hy.2]
  have ha : |(x-r)-x| < d := by rw [abs_lt]; constructor <;> linarith
  have hb : |(x+r)-x| < d := by rw [abs_lt]; constructor <;> linarith
  have h1 := h (show x-r ∈ Ioi 0 by change 0 < x-r; linarith) (show dist (x-r) x < d by simpa [Real.dist_eq] using ha)
  have h2 := h (show x+r ∈ Ioi 0 by change 0 < x+r; linarith) (show dist (x+r) x < d by simpa [Real.dist_eq] using hb)
  have h3 := h (show y ∈ Ioi 0 by change 0 < y; linarith [hy.1]) (show dist y x < d by simpa [Real.dist_eq] using hya)
  rw [Real.dist_eq,abs_lt] at h1 h2 h3
  constructor <;> rw [abs_lt] <;> constructor <;> linarith
