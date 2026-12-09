-- Prove2me | solution 1 for Noba2021.Bridges.cashSlopeThresholdMaximum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:47:46.15215+00:00
-- url     : https://prove2.me/submissions/c7bc7a3a-1d62-4d2c-ac68-856f47b0ddee

import Theorems.hex_bd.hex_91.Thm_Noba2021_Bridges_nonpositiveRightCashSlope
import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (f d : ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hf : ContinuousOn f (Ioi 0))
    (hD : ∀ t > 0, Tendsto (fun ε : ℝ => (f (t+ε)-f t)/ε) (𝓝[>] 0) (𝓝 (d t)))
    (hlo : ∀ t > 0, t < c → 0 ≤ d t)
    (hhi : ∀ t > c, d t ≤ 0)
    (h0 : c = 0 → ContinuousWithinAt f (Ioi 0) 0) :
    ∀ x > 0, f x ≤ f c := by
  intro x hx
  rcases lt_trichotomy x c with hxc|rfl|hcx
  · have hcont : ContinuousOn (fun t => -f t) (Icc x c) :=
      hf.neg.mono (fun t ht => hx.trans_le ht.1)
    have hlim (t : ℝ) (ht : t ∈ Ico x c) :
        Tendsto (fun ε : ℝ => ((-f (t+ε))-(-f t))/ε) (𝓝[>] 0) (𝓝 (-d t)) := by
      convert (hD t (hx.trans_le ht.1)).neg using 1
      funext ε
      rw [← neg_div,neg_sub]
      ring
    have H := Noba2021.Bridges.nonpositiveRightCashSlope (fun t => -f t) x c hxc.le hcont
      (fun t => -d t) (fun t ht => neg_nonpos.mpr (hlo t (hx.trans_le ht.1) ht.2)) hlim
    exact neg_le_neg_iff.mp H
  · rfl
  · have H (t : ℝ) (ht : t ∈ Ioo c x) : f x ≤ f t :=
      Noba2021.Bridges.nonpositiveRightCashSlope f t x ht.2.le
        (hf.mono (fun u hu => (hc.trans_lt ht.1).trans_le hu.1)) d
        (fun u hu => hhi u (ht.1.trans_le hu.1))
        (fun u hu => hD u ((hc.trans_lt ht.1).trans_le hu.1))
    have hcont : ContinuousWithinAt f (Ioo c x) c := by
      rcases eq_or_lt_of_le hc with h|h
      · subst c
        exact (h0 rfl).mono (fun u hu => hu.1)
      · exact ((hf c h).continuousAt (isOpen_Ioi.mem_nhds h)).continuousWithinAt
    apply continuousWithinAt_const.closure_le _ hcont H
    rw [closure_Ioo hcx.ne]
    exact ⟨le_rfl,hcx.le⟩
