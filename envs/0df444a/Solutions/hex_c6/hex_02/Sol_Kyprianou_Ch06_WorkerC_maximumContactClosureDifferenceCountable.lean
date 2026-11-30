-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.maximumContactClosureDifferenceCountable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:08:05.332448+00:00
-- url     : https://prove2.me/submissions/cb37eb25-98f4-4e9e-8a1c-2705dbd91c5d

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Closing the maximum-contact set adds at most countably many points,
since every noncontact point has a right-hand contact-free interval. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real) (w : Omega)
    (hX : ∀ t, ContinuousWithinAt (fun r => X r w) (Ici t) t)
    (hb : ∀ t, BddAbove ((fun r => X r w) '' Icc 0 t)) :
    (closure (MaximumContactTimes X w) \ MaximumContactTimes X w).Countable := by
  classical
  let C := MaximumContactTimes X w
  obtain ⟨D,hD,hdense⟩ := exists_countable_dense NNReal
  letI : Countable D := hD.to_subtype
  have hsup : Monotone (fun t => runningMaximum X t w) := by
    intro t v htv
    apply csSup_le
    · exact ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
    · rintro _ ⟨r,hr,rfl⟩
      exact le_csSup (hb v) ⟨r,⟨hr.1,hr.2.trans htv⟩,rfl⟩
  have hgap (u : ↥(closure C \ C)) : ∃ q : D, u.val < q.val ∧
      Disjoint (Ioc u.val q.val) (closure C) := by
    have hlt : X u.val w < runningMaximum X u.val w := by
      apply lt_of_le_of_ne (le_csSup (hb u.val) ⟨u.val,⟨zero_le,le_rfl⟩,rfl⟩)
      exact u.property.2
    have hp := (hX u.val).preimage_mem_nhdsWithin (Iio_mem_nhds hlt)
    obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hp
    obtain ⟨b,hub,hvb⟩ := exists_Ico_subset_of_mem_nhds hV ⟨u.val+1,by simp⟩
    have hno : C ⊆ (Ioo u.val b)ᶜ := by
      intro t ht htb
      have hlt' : X t w < runningMaximum X u.val w :=
        hsub ⟨hvb ⟨htb.1.le,htb.2⟩,htb.1.le⟩
      change X t w = runningMaximum X t w at ht
      rw [ht] at hlt'
      exact (not_lt_of_ge (hsup htb.1.le)) hlt'
    have hclosed : closure C ⊆ (Ioo u.val b)ᶜ :=
      closure_minimal hno isOpen_Ioo.isClosed_compl
    obtain ⟨q,hqd,hq⟩ := hdense.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hub)
    refine ⟨⟨q,hqd⟩,hq.1,Set.disjoint_left.mpr ?_⟩
    intro t ht hc
    exact hclosed hc ⟨ht.1,ht.2.trans_lt hq.2⟩
  choose f hf hdisj using hgap
  have hInj : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hab | hba
    · exact Set.disjoint_left.mp (hdisj a) ⟨hab,by rw [he]; exact (hf b).le⟩ b.property.1
    · exact Set.disjoint_left.mp (hdisj b) ⟨hba,by rw [← he]; exact (hf a).le⟩ a.property.1
  exact Set.countable_coe_iff.mp hInj.countable
