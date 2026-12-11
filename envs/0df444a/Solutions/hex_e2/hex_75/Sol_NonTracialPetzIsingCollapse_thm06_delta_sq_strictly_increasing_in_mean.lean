-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm06_delta_sq_strictly_increasing_in_mean
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:53:35.229883+00:00
-- url     : https://prove2.me/submissions/b49c833d-2eda-4be7-bf4e-67eabc71dc74

import Mathlib
import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (h0 m1 m2 : Int)
    (hh0 : h0 > 0) (h1 : h0 ≤ m1) (h12 : m1 < m2) :
    m1 * (m2 - h0) * (m2 - h0) - m2 * (m1 - h0) * (m1 - h0) > 0 := by
  have e : m1 * (m2 - h0) * (m2 - h0) - m2 * (m1 - h0) * (m1 - h0) = (m2 - m1) * (m1 * m2 - h0 * h0) := by ring
  rw [e]
  have h2 : h0 < m2 := by omega
  have : 0 < m1 * m2 - h0 * h0 := by nlinarith
  have : 0 < m2 - m1 := by omega
  positivity
