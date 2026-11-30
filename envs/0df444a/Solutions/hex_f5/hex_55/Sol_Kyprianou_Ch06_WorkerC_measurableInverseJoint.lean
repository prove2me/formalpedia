-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.measurableInverseJoint
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:39:52.483798+00:00
-- url     : https://prove2.me/submissions/8f9ed7f1-6671-457a-9883-647d4735e54f

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- A countable dense-time strict inverse is jointly measurable in its
level and sample point, and exact on every monotone clock path. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (L : NNReal → Omega → NNReal) (hL : ∀ t, Measurable (L t)) :
    ∃ G : NNReal × Omega → WithTop NNReal, Measurable G ∧
      ∀ w, Monotone (fun t => L t w) → ∀ r, G (r,w) = inverseLocalTime L r w := by
  classical
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense NNReal
  let S := insert 0 D
  have hSc : S.Countable := hDc.insert 0
  have hSd : Dense S := hDd.mono (Set.subset_insert _ _)
  letI : Countable S := hSc.to_subtype
  letI : Nonempty S := ⟨⟨0,Set.mem_insert _ _⟩⟩
  obtain ⟨d,hd⟩ := exists_surjective_nat S
  let I : NNReal × Omega → WithTop NNReal := fun z =>
    ⨅ n : Nat, if z.1 < L (d n).val z.2 then ((d n).val : WithTop NNReal) else ⊤
  have hI : Measurable I := by
    apply Measurable.iInf
    intro n
    exact Measurable.ite (measurableSet_lt measurable_fst ((hL (d n).val).comp measurable_snd))
      measurable_const measurable_const
  refine ⟨I,hI,?_⟩
  intro w hm r
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨t,ht,rfl⟩
    by_contra! hh
    obtain ⟨b,htb,hb⟩ := exists_between hh
    cases b using WithTop.recTopCoe with
    | top => exact (not_lt_of_ge le_top) hb
    | coe v =>
      have htv := WithTop.coe_lt_coe.mp htb
      obtain ⟨q,hq,hqr⟩ := hSd.exists_mem_open isOpen_Ioo (by
        obtain ⟨z,hzt,hzv⟩ := exists_between htv
        exact ⟨z,hzt,hzv⟩)
      obtain ⟨n,hn⟩ := hd ⟨q,hq⟩
      have heq : (d n).val = q := congrArg Subtype.val hn
      have hpass : r < L (d n).val w := by
        rw [heq]
        exact ht.trans_le (hm hqr.1.le)
      have hi : I (r,w) ≤ ((d n).val : WithTop NNReal) := by
        unfold I
        exact (iInf_le _ n).trans (by rw [if_pos hpass])
      rw [heq] at hi
      exact (not_lt_of_ge hi) ((WithTop.coe_lt_coe.mpr hqr.2).trans hb)
  · apply le_iInf
    intro n
    split_ifs with hn
    · exact sInf_le ⟨(d n).val,hn,rfl⟩
    · exact le_top
