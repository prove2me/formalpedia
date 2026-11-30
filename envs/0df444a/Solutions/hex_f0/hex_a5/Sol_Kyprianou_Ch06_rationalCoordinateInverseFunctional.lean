-- Prove2me | solution 1 for Kyprianou.Ch06.rationalCoordinateInverseFunctional
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:26:45.665018+00:00
-- url     : https://prove2.me/submissions/89af0d75-133b-498a-a069-aa7c398661b7

import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The strict inverse of a right-continuous clock is a measurable
functional of its nonnegative rational coordinates. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (f : ℚ≥0 → Omega → NNReal) (hf : ∀ q, Measurable (f q)) (s : NNReal) :
    ∃ H : Omega → WithTop NNReal, Measurable H ∧
      ∀ (L : NNReal → Omega → NNReal) (w : Omega),
        (∀ t, ContinuousWithinAt (fun u => L u w) (Ici t) t) →
        (∀ q : ℚ≥0, f q w = L (q:NNReal) w) →
        H w = inverseLocalTime L s w := by
  classical
  let H (w : Omega) := ⨅ q : ℚ≥0,
    if s < f q w then ((q:NNReal):WithTop NNReal) else ⊤
  have hm : Measurable H := Measurable.iInf fun q =>
    Measurable.ite (measurableSet_lt measurable_const (hf q)) measurable_const measurable_const
  refine ⟨H,hm,?_⟩
  intro L w hw he
  apply le_antisymm
  · by_contra! hn
    obtain ⟨r,hr,hrH⟩ := exists_between hn
    have hrtop : r ≠ ⊤ := ne_of_lt (hrH.trans_le le_top)
    obtain ⟨u,rfl⟩ := WithTop.ne_top_iff_exists.mp hrtop
    unfold inverseLocalTime at hr
    obtain ⟨_,⟨v,hv,rfl⟩,hvu⟩ := sInf_lt_iff.mp hr
    have hc : ContinuousWithinAt (fun z => (L z w:ℝ)-(s:ℝ)) (Ici v) v :=
      ((NNReal.continuous_coe.continuousAt.comp_continuousWithinAt (hw v))).sub continuousWithinAt_const
    obtain ⟨q,hvq,hqu,hq⟩ :=
      AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
        (fun z => (L z w:ℝ)-(s:ℝ)) v u (WithTop.coe_lt_coe.mp hvu)
        (sub_pos.mpr (NNReal.coe_lt_coe.mpr hv)) hc
    have hq' : s < f q w := by rw [he q]; exact NNReal.coe_lt_coe.mp (sub_pos.mp hq)
    have hle := iInf_le (fun q : ℚ≥0 =>
      if s < f q w then ((q:NNReal):WithTop NNReal) else ⊤) q
    rw [if_pos hq'] at hle
    exact (not_lt_of_gt hrH) (hle.trans_lt (WithTop.coe_lt_coe.mpr hqu))
  · unfold H
    apply le_iInf
    intro q
    by_cases hq : s < f q w
    · rw [if_pos hq]
      unfold inverseLocalTime
      apply sInf_le
      refine ⟨(q:NNReal),?_,rfl⟩
      change s < L (q:NNReal) w
      rw [← he q]
      exact hq
    · rw [if_neg hq]
      exact le_top
