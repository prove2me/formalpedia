-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.measurableInverseEvaluation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:46:06.656989+00:00
-- url     : https://prove2.me/submissions/b1bd561a-e073-4732-a0ae-bbb061b8916b

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Theorems.hex_ed.hex_a6.Thm_Kyprianou_Ch01_measurableDyadicCeilingRandomEvaluation
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (A : NNReal → Ω → Real) (L : NNReal → Ω → NNReal)
    (hA : ∀ t, Measurable (A t)) (hL : ∀ t, Measurable (L t))
    (r : NNReal) :
    ∃ G : Ω → WithTop NNReal × Real, Measurable G ∧
      ∀ w, Monotone (fun t => L t w) →
        (∀ t, ContinuousWithinAt (fun u => A u w) (Ici t) t) →
        (G w).1 = inverseLocalTime L r w ∧
        (∀ u : NNReal, inverseLocalTime L r w = (u : WithTop NNReal) →
          (G w).2 = A u w) := by
  classical
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense NNReal
  let S := insert 0 D
  have hSc : S.Countable := hDc.insert 0
  have hSd : Dense S := hDd.mono (Set.subset_insert _ _)
  letI : Countable S := hSc.to_subtype
  letI : Nonempty S := ⟨⟨0,Set.mem_insert _ _⟩⟩
  obtain ⟨d,hd⟩ := exists_surjective_nat S
  let I : Ω → WithTop NNReal := fun w =>
    ⨅ n : Nat, if r < L (d n).val w then ((d n).val : WithTop NNReal) else ⊤
  have hI : Measurable I := by
    apply Measurable.iInf
    intro n
    exact Measurable.ite (measurableSet_lt measurable_const (hL (d n).val))
      measurable_const measurable_const
  let T : Ω → NNReal := fun w => (I w).untopD 0
  have hT : Measurable T := (WithTop.measurable_untopD 0).comp hI
  let V (n : Nat) (w : Ω) :=
    A ((⌈T w * (2 : NNReal)^n⌉₊ : NNReal) / (2 : NNReal)^n) w
  have hV (n : Nat) : Measurable (V n) :=
    Kyprianou.Ch01.measurableDyadicCeilingRandomEvaluation A hA T hT n
  let H : Ω → Real := fun w => limUnder atTop (fun n : Nat => V n w)
  have hH : Measurable H :=
    (StronglyMeasurable.limUnder (fun n => (hV n).stronglyMeasurable)).measurable
  refine ⟨fun w => (I w,H w),hI.prodMk hH,?_⟩
  intro w hm hrc
  have he : I w = inverseLocalTime L r w := by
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
        have hi : I w ≤ ((d n).val : WithTop NNReal) := by
          unfold I
          exact (iInf_le _ n).trans (by rw [if_pos hpass])
        rw [heq] at hi
        exact (not_lt_of_ge hi) ((WithTop.coe_lt_coe.mpr hqr.2).trans hb)
    · apply le_iInf
      intro n
      split_ifs with hn
      · exact sInf_le ⟨(d n).val,hn,rfl⟩
      · exact le_top
  refine ⟨he,?_⟩
  intro u hu
  have htu : T w = u := by
    unfold T
    rw [he,hu,WithTop.untopD_coe]
  have hlim : Tendsto (fun n : Nat => V n w) atTop (𝓝 (A u w)) := by
    have htimes : Tendsto (fun n : Nat =>
      (⌈T w * (2 : NNReal)^n⌉₊ : NNReal) / (2 : NNReal)^n)
      atTop (nhdsWithin u (Ici u)) := by
      rw [htu]
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · exact AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto u
      · exact Eventually.of_forall (fun n =>
          AvramDividend.Classical.dyadic_ceiling_time_ge_nnreal u n)
    exact (hrc u).tendsto.comp htimes
  exact hlim.limUnder_eq
