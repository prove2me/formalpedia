-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.occupation_strict_level_detected_at_earlier_physical_time
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:03:35.245073+00:00
-- url     : https://prove2.me/submissions/dbd87b30-12cb-45cc-92a5-87bf853dbc21

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω) (u : Mass) (t : Time)
    (hu : u < Clock.occupation Y w t) :
    ∃ s : Time, s < t ∧ u < Clock.occupation Y w s := by
  have ht : 0 < t := by
    by_contra! h
    have H : t = 0 := le_antisymm h bot_le
    subst t
    simp [Clock.occupation,Icc_self,Measure.restrict_singleton,Real.volume_singleton] at hu
  by_contra! hn
  let r (q : ℚ) : Time := Real.toNNReal q
  let I := {q : ℚ // r q < t}
  let S (q : I) := Icc (0:ℝ) (r q.1 : ℝ)
  let f (z : ℝ) := Y z.toNNReal w
  have hCover : Ico (0:ℝ) (t : ℝ) = ⋃ q : I, S q := by
    ext z
    constructor
    · intro hz
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hz.2
      have hqr : (r q : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (hz.1.trans hq.le)
      exact mem_iUnion.mpr ⟨⟨q,NNReal.coe_lt_coe.mp (hqr ▸ hq')⟩,hz.1,(hqr.symm ▸ hq).le⟩
    · intro hz
      obtain ⟨q,hq⟩ := mem_iUnion.mp hz
      exact ⟨hq.1,hq.2.trans_lt (NNReal.coe_lt_coe.mpr q.2)⟩
  have hDir : Directed (· ⊆ ·) S := by
    intro q p
    rcases le_total (r q.1) (r p.1) with h | h
    · exact ⟨p,Icc_subset_Icc_right (NNReal.coe_le_coe.mpr h),Subset.rfl⟩
    · exact ⟨q,Subset.rfl,Icc_subset_Icc_right (NNReal.coe_le_coe.mpr h)⟩
  have hL : Clock.occupation Y w t ≤ u := by
    change (∫⁻ z in Icc (0:ℝ) (t:ℝ), f z ∂volume) ≤ u
    rw [Measure.restrict_congr_set (Ico_ae_eq_Icc (μ := volume)).symm,hCover,
      setLIntegral_iUnion_of_directed f hDir]
    exact iSup_le (fun q => hn (r q.1) q.2)
  exact hu.not_ge hL
