-- Prove2me | solution 1 for Kyprianou.Ch05.antitoneNormalisedShiftAtTop
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:43:17.472061+00:00
-- url     : https://prove2.me/submissions/9b080aa7-4828-4dec-a0bd-a582019a9ed6

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open Filter Set
set_option autoImplicit false

/-- A fixed additive shift preserves a normalised limit when the numerator is eventually antitone and its fixed multiplicative scales converge to the corresponding powers. -/
theorem solution (f D : Real → Real) (p a c : Real)
    (hm : AntitoneOn f (Ici a))
    (hD : ∀ᶠ x in atTop, 0 < D x)
    (hscale : ∀ k : Real, 0 < k →
      Tendsto (fun x => f (k*x)/D x) atTop (nhds (k^p))) :
    Tendsto (fun x => f (x+c)/D x) atTop (nhds 1) := by
  have hc : ContinuousAt (fun k : Real => k^p) 1 :=
    Real.continuousAt_rpow_const _ _ (by norm_num)
  have ht : Tendsto (fun k : Real => k^p) (nhds 1) (nhds 1) := by
    simpa only [Real.one_rpow] using hc.tendsto
  apply tendsto_order.2
  constructor
  · intro b hb
    have hnear : ∀ᶠ k : Real in nhdsWithin 1 (Ioi 1), b < k^p :=
      (ht.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hb)
    obtain ⟨k,hk,hbk⟩ := (hnear.and self_mem_nhdsWithin).exists
    have hk1 : 1 < k := hbk
    have hk0 : 0 < k := by linarith
    have hlim := (hscale k hk0).eventually (Ioi_mem_nhds hk)
    have hlarge : ∀ᶠ x : Real in atTop, x+c ≤ k*x := by
      filter_upwards [eventually_ge_atTop (c/(k-1))] with x hx
      have hh := (div_le_iff₀ (sub_pos.mpr hk1)).mp hx
      nlinarith
    filter_upwards [hlim,hD,hlarge,eventually_ge_atTop (a-c)] with x hx hd hl ha
    exact hx.trans_le (div_le_div_of_nonneg_right
      (hm (show x+c ∈ Ici a from by change a ≤ _; linarith)
        (show k*x ∈ Ici a from by change a ≤ _; linarith) hl) hd.le)
  · intro b hb
    have hnear : ∀ᶠ k : Real in nhdsWithin 1 (Iio 1), k^p < b :=
      (ht.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hb)
    have hpos : ∀ᶠ k : Real in nhdsWithin 1 (Iio 1), 0 < k :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0:Real)<1))
    obtain ⟨k,hkb,hk0,hk1⟩ := (hnear.and (hpos.and self_mem_nhdsWithin)).exists
    have hlim := (hscale k hk0).eventually (Iio_mem_nhds hkb)
    have hlarge : ∀ᶠ x : Real in atTop, k*x ≤ x+c := by
      filter_upwards [eventually_ge_atTop ((-c)/(1-k))] with x hx
      have hh := (div_le_iff₀ (sub_pos.mpr hk1)).mp hx
      nlinarith
    filter_upwards [hlim,hD,hlarge,eventually_ge_atTop (a/k)] with x hx hd hl ha
    have hka : a ≤ k*x := by
      have hh := (div_le_iff₀ hk0).mp ha
      simpa only [mul_comm] using hh
    exact (div_le_div_of_nonneg_right
      (hm (show k*x ∈ Ici a from hka)
        (show x+c ∈ Ici a from hka.trans hl) hl) hd.le).trans_lt hx
