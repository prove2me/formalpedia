-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.strict_operational_window_inverse_is_unclamped_by_wider_bands
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:18:54.874085+00:00
-- url     : https://prove2.me/submissions/c70793da-bf75-4144-804b-f838649c1dda

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_d7.hex_6b.Thm_Kyprianou_Ch10_LampertiRepair_occupation_strict_level_detected_at_earlier_physical_time

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem solution
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω) (b : Time)
    (u : Mass) (hu : u < Clock.occupation Y w b)
    (hBand : ∃ d D : Time, 0 < d ∧ ∀ t ≤ b, (d : Mass) < Y t w ∧ Y t w < (D : Mass)) :
    ∃ d D : Time, 0 < d ∧ ∀ (d' D' T : Time), d' ≤ d → D ≤ D' → b ≤ T →
      let stop := min (sInf {t : Mass | t ≠ ⊤ ∧ (Y t.toNNReal w < (d' : Mass) ∨
        (D' : Mass) < Y t.toNNReal w)}) (T : Mass)
      Clock.inverse (Clock.occupation Y w) u < (b : Mass) ∧
        ∀ v ≤ u, min (Clock.inverse (Clock.occupation Y w) v) stop =
          Clock.inverse (Clock.occupation Y w) v := by
  obtain ⟨d,D,hd,hBounds⟩ := hBand
  obtain ⟨s,hs,hsu⟩ := Kyprianou.Ch10.LampertiRepair.occupation_strict_level_detected_at_earlier_physical_time Y w u b hu
  refine ⟨d,D,hd,?_⟩
  intro d' D' T hd' hD' hT
  let A := Clock.occupation Y w
  let stop := min (sInf {t : Mass | t ≠ ⊤ ∧ (Y t.toNNReal w < (d' : Mass) ∨
    (D' : Mass) < Y t.toNNReal w)}) (T : Mass)
  have hSafe : (b : Mass) ≤ stop := by
    refine le_min ?_ (ENNReal.coe_le_coe.mpr hT)
    apply le_sInf
    rintro z ⟨hz,hzo⟩
    by_contra! h
    have hc : (z.toNNReal : Mass) = z := ENNReal.coe_toNNReal hz
    have he : z.toNNReal < b := ENNReal.coe_lt_coe.mp (hc.symm ▸ h)
    have HI := hBounds z.toNNReal he.le
    rcases hzo with H | H
    · exact H.not_ge ((ENNReal.coe_le_coe.mpr hd').trans HI.1.le)
    · exact H.not_ge (HI.2.le.trans (ENNReal.coe_le_coe.mpr hD'))
  have hθ (v : Mass) (hv : v ≤ u) : Clock.inverse A v ≤ (s : Mass) := by
    apply sInf_le
    exact ⟨ENNReal.coe_ne_top,by simpa only [ENNReal.toNNReal_coe] using hv.trans_lt hsu⟩
  exact ⟨(hθ u le_rfl).trans_lt (ENNReal.coe_lt_coe.mpr hs),
    fun v hv => min_eq_left ((hθ v hv).trans ((ENNReal.coe_le_coe.mpr hs.le).trans hSafe))⟩
