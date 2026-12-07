-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.finite_mass_and_clock_on_short_right_window
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T03:46:33.972332+00:00
-- url     : https://prove2.me/submissions/e021d0b4-81b7-4ae1-97f0-2a968fd71120

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (r : Time)
    (hR : ContinuousWithinAt (fun t => Y.process t w) (Ici r) r)
    (hMass : Y.process r w < ⊤)
    (hF : Clock.occupation Y.process w r < ⊤) :
    ∃ b : Time, r < b ∧ Clock.occupation Y.process w b < ⊤ ∧
      ∀ t ∈ Icc r b, Y.process t w < ⊤ := by
  obtain ⟨M,hM,hMt⟩ := exists_between hMass
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hR.eventually (gt_mem_nhds hM))
  let δ : Time := ⟨ε / 2, by positivity⟩
  let b := r + δ
  have hδ : 0 < δ := by exact_mod_cast half_pos hε
  have hrb : r < b := lt_add_of_pos_right _ hδ
  have H (t : Time) (ht : t ∈ Icc r b) : Y.process t w < M := by
    have hrt : (r : ℝ) ≤ t := NNReal.coe_le_coe.mpr ht.1
    have htb : (t : ℝ) ≤ (r : ℝ) + ε / 2 := NNReal.coe_le_coe.mpr ht.2
    have hD : t ∈ Metric.ball r ε := by
      rw [Metric.mem_ball,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr hrt)]
      linarith
    exact hball (show t ∈ Metric.ball r ε ∩ Ici r from ⟨hD,ht.1⟩)
  have hTail : (∫⁻ z in Ioc (r : ℝ) (b : ℝ), Y.process z.toNNReal w) < ⊤ := by
    have hBound : ∀ᵐ z ∂(volume : Measure ℝ).restrict (Ioc (r : ℝ) (b : ℝ)),
        Y.process z.toNNReal w ≤ M := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      have hz0 : 0 ≤ z := r.coe_nonneg.trans hz.1.le
      have hz' : z.toNNReal ∈ Icc r b := by
        change r ≤ z.toNNReal ∧ z.toNNReal ≤ b
        rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hz0]
        exact ⟨hz.1.le,hz.2⟩
      exact (H z.toNNReal hz').le
    refine lt_of_le_of_lt (lintegral_mono_ae hBound) ?_
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.mul_lt_top hMt ENNReal.ofReal_lt_top
  refine ⟨b,hrb,?_,fun t ht => (H t ht).trans hMt⟩
  have hDisj : Disjoint (Icc (0 : ℝ) (r : ℝ)) (Ioc (r : ℝ) (b : ℝ)) :=
    disjoint_left.2 fun _ hs ht => ht.1.not_ge hs.2
  unfold Clock.occupation at hF ⊢
  rw [← Icc_union_Ioc_eq_Icc r.coe_nonneg (NNReal.coe_le_coe.mpr hrb.le),
    Measure.restrict_union hDisj measurableSet_Ioc, lintegral_add_measure]
  exact ENNReal.add_lt_top.mpr ⟨hF,hTail⟩

