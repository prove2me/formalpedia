-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.clock_local_band_left_geometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:52:34.506841+00:00
-- url     : https://prove2.me/submissions/e07bd046-e23f-4b4f-a41d-39cc82c3127b

import Theorems.hex_8d.hex_2f.Thm_Kyprianou_Ch10_LampertiRepair_finite_band_population_supplies_clipped_positive_weight
import Theorems.hex_67.hex_9b.Thm_Kyprianou_Ch10_LampertiRepair_original_population_clock_stops_and_transports_compensator
import Theorems.hex_de.hex_37.Thm_Kyprianou_Ch10_LampertiRepair_strict_occupation_inverse_at_flat_or_infinite_endpoint
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} (Y : Time → Ω → Mass) (w : Ω)
    (hY : Measurable (fun t => Y t w)) (b d D : Time)
    (hd : 0 < d) (hdD : d ≤ D)
    (hBand : ∀ t ≤ b, (d : Mass) ≤ Y t w ∧ Y t w ≤ (D : Mass))
    (u : Time) (hu : 0 < u) (hub : (u : Mass) < Clock.occupation Y w b) :
    let A := Clock.occupation Y w
    let a := (Clock.inverse A (u : Mass)).toNNReal
    0 < a ∧ a < b ∧ A a = (u : Mass) ∧ (∀ r < a, A r < (u : Mass)) ∧
      Tendsto A (𝓝[<] a) (𝓝 (u : Mass)) := by
  let A := Clock.occupation Y w
  let a := (Clock.inverse A (u : Mass)).toNNReal
  obtain ⟨clip,hC,hI,hBounds,hExact⟩ :=
    Kyprianou.Ch10.LampertiRepair.finite_band_population_supplies_clipped_positive_weight (fun t => Y t w) hY d D hd hdD
  have hAgree (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) (b : ℝ)) : Y r.toNNReal w = (clip r : Mass) := by
    have H := hBand r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2.le)
    exact (hExact r H.1 H.2).symm
  obtain ⟨inv,_,hClock,_,_⟩ := Kyprianou.Ch10.LampertiRepair.original_population_clock_stops_and_transports_compensator
    Y w clip b hC hI d (NNReal.coe_pos.mpr hd) (fun r => NNReal.coe_le_coe.mpr (hBounds r).1) hAgree
  let c (r : ℝ) := ∫ s in 0..r, (clip s : ℝ)
  let C (r : Time) : Mass := ENNReal.ofReal (c r)
  have hClock' : ∀ t ≤ b, A t = C t := hClock
  have hc : Continuous c := intervalIntegral.continuous_primitive hI 0
  have hCc : Continuous C := ENNReal.continuous_ofReal.comp (hc.comp NNReal.continuous_coe)
  have hC0 : c 0 = 0 := by simp [c]
  have hcs : StrictMono c := by
    intro x y hxy
    have hcomp : (d : ℝ) * (y-x) ≤ ∫ r in x..y, (clip r : ℝ) := by
      simpa [mul_comm] using (intervalIntegral.integral_mono hxy.le
        (intervalIntegrable_const (μ := volume) (c := (d : ℝ))) (hI x y)
        (fun r => NNReal.coe_le_coe.mpr (hBounds r).1))
    have hadd : c x + (∫ r in x..y, (clip r : ℝ)) = c y :=
      intervalIntegral.integral_add_adjacent_intervals (hI 0 x) (hI x y)
    have hpos : 0 < (d : ℝ)*(y-x) := mul_pos (NNReal.coe_pos.mpr hd) (sub_pos.mpr hxy)
    linarith
  have hCstrict : StrictMono C := fun x y hxy => ENNReal.ofReal_lt_ofReal_iff'.mpr
    ⟨hcs (NNReal.coe_lt_coe.mpr hxy),hC0 ▸ hcs (NNReal.coe_pos.mpr (zero_le.trans_lt hxy))⟩
  have hr (t : Time) (ht : t < b) : ContinuousWithinAt A (Ici t) t := by
    have hNear : ∀ᶠ r in 𝓝[≥] t, r < b := nhdsWithin_le_nhds (Iio_mem_nhds ht)
    exact hCc.continuousAt.continuousWithinAt.congr_of_eventuallyEq
      (hNear.mono fun r hr => hClock' r hr.le) (hClock t ht.le)
  obtain ⟨hinv,hLev⟩ := (Kyprianou.Ch10.LampertiRepair.strict_occupation_inverse_at_flat_or_infinite_endpoint Y w b u hr).1 hub
  change A a = (u : Mass) at hLev
  have hab : a < b := ENNReal.coe_lt_coe.mp (by
    change ((Clock.inverse A (u : Mass)).toNNReal : Mass) < (b : Mass)
    rwa [ENNReal.coe_toNNReal (hinv.trans ENNReal.coe_lt_top).ne])
  have ha0 : 0 < a := by
    by_contra! h
    have h0 := le_antisymm h zero_le
    have he : A a = 0 := by rw [h0,hClock' 0 (zero_le : 0 ≤ b)]; simp [C,c]
    exact (ENNReal.coe_pos.mpr hu).ne' (hLev.symm.trans he)
  have hBelow (r : Time) (hr : r < a) : A r < (u : Mass) := by
    rw [← hLev,hClock' r (hr.trans hab).le,hClock' a hab.le]
    exact hCstrict hr
  have hNear : ∀ᶠ r in 𝓝[<] a, r ≤ b := nhdsWithin_le_nhds (Iic_mem_nhds hab)
  have hh : Tendsto C (𝓝[<] a) (𝓝 (u : Mass)) := by
    rw [← hLev,hClock' a hab.le]
    exact hCc.continuousAt.continuousWithinAt
  exact ⟨ha0,hab,hLev,hBelow,hh.congr' (hNear.mono fun r hr => (hClock' r hr).symm)⟩
