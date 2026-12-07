-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.zero_splice_contradicts_monotone_path_support
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:22:31.366578+00:00
-- url     : https://prove2.me/submissions/a72efed8-d70b-462a-9386-a3ed2246f521

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (V : Time → ℝ × ℝ) (L ζ : Mass) (X : Time → ℝ) (x : ℝ)
    (hx : 0 < x) (hζ : 0 < ζ) (h0 : X 0 = 0)
    (hRC : ContinuousWithinAt X (Ici (0:Time)) 0)
    (hSplice : ∀ t : Time, L < (t : Mass) →
      V t = if ((t - L.toNNReal : Time) : Mass) < ζ then (X (t - L.toNNReal),0) else (0,1))
    (hLaw : ∀ q : ℚ, let y := V (Real.toNNReal (q : ℝ)); y.2 = 0 → x ≤ y.1) :
    L = ⊤ := by
  by_contra hFin
  let l := L.toNNReal
  have hc : (l : Mass) = L := ENNReal.coe_toNNReal hFin
  have hLo : ∀ᶠ t : Time in nhdsWithin (0:Time) (Ici 0), X t < x :=
    hRC.eventually (gt_mem_nhds (show X 0 < x by rwa [h0]))
  have hSur : ∀ᶠ t : Time in nhdsWithin (0:Time) (Ici 0), (t : Mass) < ζ :=
    nhdsWithin_le_nhds (ENNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds (by simpa using hζ)))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp (hLo.and hSur)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (l : ℝ) < (l : ℝ)+ε by linarith)
  let t := Real.toNNReal (q : ℝ)
  let d := t-l
  have ht : (t : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (l.coe_nonneg.trans hq.le)
  have hlt : l < t := by rw [← NNReal.coe_lt_coe,ht]; exact hq
  have hd : (d : ℝ) = (q : ℝ)-l := by rw [NNReal.coe_sub hlt.le,ht]
  have hbd : d ∈ Metric.ball (0:Time) ε := by
    rw [Metric.mem_ball,NNReal.dist_eq,NNReal.coe_zero,sub_zero,hd,abs_of_nonneg (sub_nonneg.mpr hq.le)]
    linarith
  obtain ⟨hXc,hZc⟩ := hball ⟨hbd,show 0 ≤ d from zero_le⟩
  have hV : V t = (X d,0) := (hSplice t (hc ▸ ENNReal.coe_lt_coe.mpr hlt)).trans (if_pos hZc)
  have hh := hLaw q
  change (V t).2 = 0 → x ≤ (V t).1 at hh
  rw [hV] at hh
  exact hXc.not_ge (hh rfl)
