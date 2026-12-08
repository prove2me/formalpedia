-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.zeroCandidateFromLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:49:21.395375+00:00
-- url     : https://prove2.me/submissions/5a686cf6-7318-4148-bf05-e8d6cd577f9f

import Mathlib.Topology.Order.Basic
import Mathlib.Tactic
open Filter Set
open scoped Topology
set_option autoImplicit false

theorem solution (b : ℝ → ℝ) (hb : ∀ r > 0, 0 ≤ b r)
    (hm : MonotoneOn b (Ioi 0)) (hlim : Tendsto b atTop (𝓝 0)) :
    ∀ r > 0, b r = 0 := by
  intro r hr
  apply le_antisymm _ (hb r hr)
  by_contra! h
  have H : ∀ᶠ s in atTop, b s < b r :=
    hlim.eventually (Iio_mem_nhds h)
  obtain ⟨s,hs,hS⟩ := ((eventually_ge_atTop r).and H).exists
  exact (not_lt_of_ge (hm hr (hr.trans_le hs) hs)) hS
