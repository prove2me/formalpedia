-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.clockRightPlateauOffContactV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:35:51.064912+00:00
-- url     : https://prove2.me/submissions/cca46c52-342d-43bf-adf9-d63b508ceb9a

import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic.Linarith
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Away from a maximum contact, a right-continuous compactly bounded
path has a right neighbourhood with constant supported local time. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega) (t : NNReal)
    (hRC : ∀ r, ContinuousWithinAt (fun u => X u w) (Ici r) r)
    (hb : ∀ r, BddAbove ((fun u : NNReal => X u w) '' Icc 0 r))
    (hm : Monotone (fun u => L u w))
    (hL : HasLocalTimeSupportAtMaximum X L w)
    (hn : X t w ≠ runningMaximum X t w) :
    ∃ u : NNReal, t < u ∧ L u w = L t w := by
  have hle : X t w ≤ runningMaximum X t w :=
    le_csSup (hb t) ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩
  have hgap := lt_of_le_of_ne hle hn
  obtain ⟨delta, hd, hdelta⟩ := Metric.continuousWithinAt_iff.mp (hRC t)
    (runningMaximum X t w - X t w) (sub_pos.mpr hgap)
  let u := t + delta.toNNReal
  have htu : t < u := lt_add_of_pos_right _ (Real.toNNReal_pos.mpr hd)
  obtain ⟨v, htv, hvu⟩ := exists_between htu
  have hNo (r : NNReal) (hr : r ∈ Ioo t u) :
      X r w ≠ runningMaximum X r w := by
    have hdist : dist r t < delta := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hr.1.le))]
      have h : (r : Real) < (t : Real) + (delta.toNNReal : Real) := by
        exact_mod_cast hr.2
      rw [Real.coe_toNNReal _ hd.le] at h
      linarith
    have hh := hdelta (show r ∈ Ici t from hr.1.le) hdist
    rw [Real.dist_eq, abs_lt] at hh
    have hlow : X r w < runningMaximum X t w := by linarith [hh.2]
    have hmono : runningMaximum X t w ≤ runningMaximum X r w := by
      unfold runningMaximum
      apply csSup_le (show ((fun u => X u w) '' Icc 0 t).Nonempty from
        ⟨X t w, ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩⟩)
      rintro _ ⟨a, ha, rfl⟩
      exact le_csSup (hb r) ⟨a, ⟨ha.1, ha.2.trans hr.1.le⟩, rfl⟩
    exact ne_of_lt (hlow.trans_le hmono)
  obtain ⟨f, hf, hs⟩ := hL
  let m := f.measure + ENNReal.ofReal (L 0 w : Real) • Measure.dirac (0 : NNReal)
  have hc : closure (MaximumContactTimes X w) ⊆ (Ioo t u)ᶜ := by
    apply closure_minimal _ isOpen_Ioo.isClosed_compl
    intro r hr hru
    exact hNo r hru hr
  have hsub : Ioc t v ⊆ m.supportᶜ := by
    intro r hr hmem
    have h' : r ∈ closure (MaximumContactTimes X w) := by
      rw [← hs]
      exact hmem
    exact hc h' ⟨hr.1, hr.2.trans_lt hvu⟩
  have hzero : m (Ioc t v) = 0 :=
    measure_mono_null hsub m.measure_compl_support
  have hfzero : f.measure (Ioc t v) = 0 := by
    change ((f.measure + ENNReal.ofReal (L 0 w : Real) • Measure.dirac 0 : Measure NNReal) (Ioc t v)) = 0 at hzero
    rw [Measure.add_apply] at hzero
    exact (add_eq_zero.mp hzero).1
  rw [f.measure_Ioc, hf, hf, ENNReal.ofReal_eq_zero] at hfzero
  exact ⟨v, htv, le_antisymm (by exact_mod_cast (sub_nonpos.mp hfzero)) (hm htv.le)⟩
