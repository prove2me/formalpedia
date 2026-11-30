-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.noncontactClockImageCountable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:32:00.189143+00:00
-- url     : https://prove2.me/submissions/bc4983e5-daf0-4899-beaa-f27940fa5141

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- The local-time levels of noncontact instants form a countable set.
Every noncontact instant has an interval immediately to its right on
which the clock is constant. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega)
    (hX : ∀ t, ContinuousWithinAt (fun r => X r w) (Ici t) t)
    (hb : ∀ t, BddAbove ((fun r => X r w) '' Icc 0 t))
    (hL : HasLocalTimeSupportAtMaximum X L w) :
    ((fun t => L t w) '' (MaximumContactTimes X w)ᶜ).Countable := by
  obtain ⟨D,hD,hdense⟩ := exists_countable_dense NNReal
  obtain ⟨f,hf,hs⟩ := hL
  let mu := f.measure + ENNReal.ofReal (L 0 w : Real) • Measure.dirac 0
  have hsup : Monotone (fun t => runningMaximum X t w) := by
    intro t v htv
    apply csSup_le
    · exact ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
    · rintro _ ⟨r,hr,rfl⟩
      exact le_csSup (hb v) ⟨r,⟨hr.1,hr.2.trans htv⟩,rfl⟩
  apply (hD.image (fun t => L t w)).mono
  rintro y ⟨u,hu,rfl⟩
  have hlt : X u w < runningMaximum X u w := by
    apply lt_of_le_of_ne (le_csSup (hb u) ⟨u,⟨zero_le,le_rfl⟩,rfl⟩)
    exact hu
  have hp := (hX u).preimage_mem_nhdsWithin (Iio_mem_nhds hlt)
  obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hp
  obtain ⟨b,hub,hvb⟩ := exists_Ico_subset_of_mem_nhds hV ⟨u+1,by simp⟩
  have hno : MaximumContactTimes X w ⊆ (Ioo u b)ᶜ := by
    intro t ht htb
    have hlt' : X t w < runningMaximum X u w :=
      hsub ⟨hvb ⟨htb.1.le,htb.2⟩,htb.1.le⟩
    change X t w = runningMaximum X t w at ht
    rw [ht] at hlt'
    exact (not_lt_of_ge (hsup htb.1.le)) hlt'
  have hs' : mu.support ⊆ (Ioo u b)ᶜ := by
    change (f.measure + ENNReal.ofReal (L 0 w : Real) • Measure.dirac 0).support ⊆ _
    rw [hs]
    exact closure_minimal hno isOpen_Ioo.isClosed_compl
  obtain ⟨q,hqd,hq⟩ := hdense.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hub)
  have hnull : mu (Ioc u q) = 0 := by
    apply le_antisymm _ bot_le
    calc
      mu (Ioc u q) ≤ mu mu.supportᶜ := measure_mono (by
        intro t ht hts
        exact (hs' hts) ⟨ht.1,ht.2.trans_lt hq.2⟩)
      _ = 0 := Measure.measure_compl_support
  have hle : f.measure (Ioc u q) ≤ mu (Ioc u q) := by
    change f.measure (Ioc u q) ≤ (f.measure + _) (Ioc u q)
    rw [Measure.add_apply]
    exact le_self_add
  have hz : f.measure (Ioc u q) = 0 := le_antisymm (hle.trans_eq hnull) bot_le
  rw [StieltjesFunction.measure_Ioc,hf,hf] at hz
  have hqle : L q w ≤ L u w := by exact_mod_cast sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hz)
  have huq : L u w ≤ L q w := by
    have h := f.mono hq.1.le
    rw [hf,hf] at h
    exact_mod_cast h
  exact ⟨q,hqd,le_antisymm hqle huq⟩
