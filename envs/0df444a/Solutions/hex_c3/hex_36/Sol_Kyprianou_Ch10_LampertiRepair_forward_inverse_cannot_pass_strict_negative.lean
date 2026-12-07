-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.forward_inverse_cannot_pass_strict_negative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:51:03.864976+00:00
-- url     : https://prove2.me/submissions/26480d03-8efe-4825-aab1-f605ff34ec44

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem solution (f : Time → ℝ)
    (hR : ∀ s, ContinuousWithinAt f (Ici s) s) (u : Time) :
    Clock.inverse (Clock.reciprocal (fun s (_ : Unit) => f s) ()) (u : Mass) ≤
      Levy.firstStrictNegative (fun s (_ : Unit) => f s) () := by
  let A := Clock.reciprocal (fun s (_ : Unit) => f s) ()
  let θ := Clock.inverse A (u : Mass)
  have hTop (r b : Time) (hn : f r < 0) (hr : r < b) : A b = ⊤ := by
    have H : ∀ᶠ s in 𝓝[≥] r, f s < 0 := (hR r).eventually_lt_const hn
    obtain ⟨U,hU,hUN⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp H
    obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hU
    let d : ℝ := min ε ((b : ℝ) - (r : ℝ)) / 2
    have hd : 0 < d := by
      exact half_pos (lt_min hε (sub_pos.mpr (show (r : ℝ) < (b : ℝ) from hr)))
    have hdε : d < ε := (half_lt_self (lt_min hε (sub_pos.mpr (show (r : ℝ) < (b : ℝ) from hr)))).trans_le (min_le_left _ _)
    have hdb : d < (b : ℝ) - (r : ℝ) :=
      (half_lt_self (lt_min hε (sub_pos.mpr (show (r : ℝ) < (b : ℝ) from hr)))).trans_le (min_le_right _ _)
    let J := Ioo (r : ℝ) ((r : ℝ) + d)
    have hJ : J ⊆ Icc (0 : ℝ) (b : ℝ) := by
      intro v hv
      exact ⟨r.coe_nonneg.trans hv.1.le, hv.2.le.trans (by linarith)⟩
    have hNeg (v : ℝ) (hv : v ∈ J) : f (Real.toNNReal v) < 0 := by
      have hv0 : 0 ≤ v := r.coe_nonneg.trans hv.1.le
      have hr' : r ≤ Real.toNNReal v := by
        change (r : ℝ) ≤ (Real.toNNReal v : ℝ)
        rw [Real.coe_toNNReal v hv0]
        exact hv.1.le
      have hB : Real.toNNReal v ∈ Metric.ball r ε := by
        change dist (Real.toNNReal v : ℝ) (r : ℝ) < ε
        rw [Real.coe_toNNReal v hv0, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hv.1.le)]
        exact (sub_lt_iff_lt_add.mpr (by simpa [add_comm] using hv.2)).trans hdε
      exact hUN ⟨hBall hB,hr'⟩
    have hTopJ : (∫⁻ v in J, Clock.positiveReciprocal (f (Real.toNNReal v))) = ⊤ := by
      have H' : (fun v => Clock.positiveReciprocal (f (Real.toNNReal v))) =ᵐ[volume.restrict J] fun _ => ⊤ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        simp [Clock.positiveReciprocal,(hNeg v hv).le.not_gt]
      rw [lintegral_congr_ae H',lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      have hn' : ENNReal.ofReal ((r : ℝ)+d-(r : ℝ)) ≠ 0 := by
        exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      exact ENNReal.top_mul hn'
    apply top_unique
    rw [← hTopJ]
    exact lintegral_mono_set hJ
  apply le_sInf
  intro r hr
  have hrF : r ≠ ⊤ := hr.1
  have hrN : f r.toNNReal < 0 := hr.2
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  by_cases hbF : b = ⊤
  · rw [hbF]
    exact le_top
  · have hb' : r.toNNReal < b.toNNReal := by
      rwa [← ENNReal.coe_lt_coe,ENNReal.coe_toNNReal hrF,ENNReal.coe_toNNReal hbF]
    change θ ≤ b
    change sInf {v : Mass | v ≠ ⊤ ∧ (u : Mass) < A v.toNNReal} ≤ b
    exact sInf_le ⟨hbF,by rw [hTop r.toNNReal b.toNNReal hrN hb']; exact ENNReal.coe_lt_top⟩
