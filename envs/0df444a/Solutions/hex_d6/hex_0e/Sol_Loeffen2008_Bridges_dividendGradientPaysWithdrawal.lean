-- Prove2me | solution 1 for Loeffen2008.Bridges.dividendGradientPaysWithdrawal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T23:57:02.54109+00:00
-- url     : https://prove2.me/submissions/f9e839db-5b59-44fa-be46-4ee920fe96aa

import Mathlib
open MeasureTheory Set
set_option autoImplicit false

theorem solution (v : ℝ → ℝ) (hv : ContinuousOn v (Ici 0))
    (hD : DifferentiableOn ℝ v (Ioi 0)) (hder : ∀ t > 0, 1 ≤ deriv v t)
    (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    y-x ≤ v y-v x := by
  let g := fun t => v t-t
  have hc : ContinuousOn g (Ici (0:ℝ)) := hv.sub continuous_id.continuousOn
  have hd : DifferentiableOn ℝ g (interior (Ici (0:ℝ))) := by
    rw [interior_Ici]
    exact hD.sub differentiableOn_id
  have hpos : ∀ t ∈ interior (Ici (0:ℝ)), 0 ≤ deriv g t := by
    rw [interior_Ici]
    intro t ht
    have H := (((hD t ht).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt.sub (hasDerivAt_id t)).deriv
    change 0 ≤ deriv (v - id) t
    rw [H]
    exact sub_nonneg.mpr (hder t ht)
  have HM := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) hc hd hpos
  have h := HM (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans hxy)) hxy
  change v x-x ≤ v y-y at h
  linarith
