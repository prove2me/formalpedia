-- Prove2me | solution 1 for Kyprianou.Ch04.strictThresholdScalarRightV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:15:03.134898+00:00
-- url     : https://prove2.me/submissions/d7eb8ec6-7e04-4f6c-bf0b-3037114c7ec4

import Mathlib
open Filter Set Topology
set_option autoImplicit false
/-- A strict threshold indicator is right continuous. -/
theorem solution (x y a : ℝ) :
    Tendsto (fun r : ℝ => if r < x then y else 0) (𝓝[Ici a] a)
      (𝓝 (if a < x then y else 0)) := by
  apply tendsto_const_nhds.congr'
  by_cases h : a < x
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with r hr
    simp [h,show r < x from hr]
  · filter_upwards [self_mem_nhdsWithin (s := Ici a) (a := a)] with r hr
    have hn : ¬ r < x := not_lt.mpr ((not_lt.mp h).trans hr)
    simp [h,hn]
