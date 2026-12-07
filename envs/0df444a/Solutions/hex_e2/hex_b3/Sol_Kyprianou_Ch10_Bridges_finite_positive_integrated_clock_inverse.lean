-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.finite_positive_integrated_clock_inverse
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T22:24:57.035486+00:00
-- url     : https://prove2.me/submissions/baf8c92f-b5b3-440c-95dc-6617684fcffd

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-! Clock inversion adapted to extended-valued Chapter 10 clocks from
PaperLib/Probability/BranchingProcess/ContinuousState.lean, §4,
commit 91adefe6461210c45db016e24d90cbff62062886. The PaperLib
contributors' source is Apache-2.0. -/

open MeasureTheory

private theorem clock_inverse_of_locally_strict_increase
    (A : Time → Mass) (hm : Monotone A) (r b : Time) (hr : r < b)
    (hs : StrictMonoOn A (Icc r b)) :
    Clock.inverse A (A r) = (r : Mass) := by
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    let s := min (r + ε) b
    have hrs : r < s := lt_min (lt_add_of_pos_right _ hε) hr
    have hAs := hs (show r ∈ Icc r b from ⟨le_rfl,hr.le⟩)
      (show s ∈ Icc r b from ⟨hrs.le,min_le_right _ _⟩) hrs
    have hI : Clock.inverse A (A r) ≤ (s : Mass) :=
      sInf_le ⟨ENNReal.coe_ne_top, by simpa only [ENNReal.toNNReal_coe] using hAs⟩
    exact hI.trans (by
      rw [← ENNReal.coe_add]
      exact ENNReal.coe_le_coe.mpr (min_le_left _ _))
  · apply le_sInf
    rintro z ⟨hz,hA⟩
    rw [← ENNReal.coe_toNNReal hz, ENNReal.coe_le_coe]
    exact (hm.reflect_lt hA).le



theorem solution
    (f : ℝ → Mass) (hf : Measurable f) (r b : Time) (hr : r < b)
    (hfinite : (∫⁻ s in Icc (0:ℝ) (b:ℝ), f s) ≠ ⊤)
    (hpos : ∀ s ∈ Ioc (r:ℝ) (b:ℝ), 0 < f s) :
    let A := fun t : Time => ∫⁻ s in Icc (0:ℝ) (t:ℝ), f s
    Clock.inverse A (A r) = (r : Mass) := by
  let A := fun t : Time => ∫⁻ s in Icc (0:ℝ) (t:ℝ), f s
  have hm : Monotone A := fun _ _ h => lintegral_mono_set (Icc_subset_Icc_right (by exact_mod_cast h))
  apply clock_inverse_of_locally_strict_increase A hm r b hr
  intro x hx y hy hxy
  have hx0 : 0 ≤ (x : ℝ) := x.coe_nonneg
  have hxyR : (x : ℝ) < y := by exact_mod_cast hxy
  have hfX : A x ≠ ⊤ := ne_top_of_le_ne_top hfinite (hm hx.2)
  have he : Icc (0:ℝ) (x:ℝ) ∪ Ioc (x:ℝ) (y:ℝ) = Icc (0:ℝ) (y:ℝ) := by
    ext z
    constructor
    · rintro (hz | hz)
      · exact ⟨hz.1,hz.2.trans hxyR.le⟩
      · exact ⟨hx0.trans hz.1.le,hz.2⟩
    · intro hz
      by_cases h : z ≤ x
      · exact Or.inl ⟨hz.1,h⟩
      · exact Or.inr ⟨lt_of_not_ge h,hz.2⟩
  have hd : Disjoint (Icc (0:ℝ) (x:ℝ)) (Ioc (x:ℝ) (y:ℝ)) := by
    refine disjoint_left.2 fun _ h h' => h'.1.not_ge h.2
  have hinc : 0 < ∫⁻ s in Ioc (x:ℝ) (y:ℝ), f s := by
    rw [lintegral_pos_iff_support hf, Measure.restrict_apply (measurableSet_support hf)]
    have hsub : Ioc (x:ℝ) (y:ℝ) ⊆ Function.support f ∩ Ioc (x:ℝ) (y:ℝ) := by
      intro s hs
      refine ⟨(hpos s ⟨?_,?_⟩).ne',hs⟩
      · exact (show (r:ℝ) ≤ x by exact_mod_cast hx.1).trans_lt hs.1
      · exact hs.2.trans (by exact_mod_cast hy.2)
    exact (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxyR) :
      0 < volume (Ioc (x:ℝ) (y:ℝ))).trans_le (measure_mono hsub)
  change A x < ∫⁻ s in Icc (0:ℝ) (y:ℝ), f s
  rw [← he, lintegral_union measurableSet_Ioc hd]
  exact ENNReal.lt_add_right hfX hinc.ne'
