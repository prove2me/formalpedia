-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_reverse_upper_observations_are_rationally_visible
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T10:53:20.88615+00:00
-- url     : https://prove2.me/submissions/649b0256-5913-415b-92ba-8955571ef63a

import Theorems.hex_b6.hex_5e.Thm_Kyprianou_Ch10_Bridges_extended_clock_inverse_right_continuous
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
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

theorem solution (Y : Time → Mass) (A : Time → Mass) (L : Mass) (z : Time)
    (hY : ∀ t, ContinuousWithinAt Y (Ici t) t)
    (hBefore : ∀ t : Time, (t : Mass) < L →
      Clock.inverse A (t : Mass) ≠ ⊤ ∧ (Y (Clock.inverse A (t : Mass)).toNNReal) ≠ ⊤) :
    let V (t : Time) := if (t : Mass) < L then
      ((Y (Clock.inverse A (t : Mass)).toNNReal).toReal,0) else ((0,1) : ℝ × ℝ)
    ∀ (t : Time) (a : Mass), (V t).2 = 0 → (z : ℝ) < (V t).1 → (t : Mass) < a →
      ∃ q : ℚ, (Real.toNNReal (q : ℝ) : Mass) < a ∧
        (V (Real.toNNReal (q : ℝ))).2 = 0 ∧ (z : ℝ) < (V (Real.toNNReal (q : ℝ))).1 := by
  let V (t : Time) := if (t : Mass) < L then
    ((Y (Clock.inverse A (t : Mass)).toNNReal).toReal,0) else ((0,1) : ℝ × ℝ)
  dsimp only
  intro t a ht hz ha
  have hL : (t : Mass) < L := by
    by_contra h
    change (V t).2 = 0 at ht
    simp [V,h] at ht
  let θ (u : Time) := Clock.inverse A (u : Mass)
  have hc : ContinuousWithinAt θ (Ici t) t := by
    apply (Kyprianou.Ch10.Bridges.extended_clock_inverse_right_continuous A (t : Mass)).comp
      ENNReal.continuous_coe.continuousWithinAt
    exact fun r hr => ENNReal.coe_le_coe.mpr hr
  have hm : Monotone θ := by
    intro u v huv
    exact sInf_le_sInf (fun _ hw => ⟨hw.1,(ENNReal.coe_le_coe.mpr huv).trans_lt hw.2⟩)
  have hlN : ∀ᶠ u : Time in 𝓝[≥] t, (u : Mass) < L :=
    nhdsWithin_le_nhds (ENNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds hL))
  have hθ : Tendsto (fun u => (θ u).toNNReal) (𝓝[≥] t) (𝓝[≥] (θ t).toNNReal) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(ENNReal.tendsto_toNNReal (hBefore t hL).1).comp hc.tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin,hlN] with u hu huL
    exact ENNReal.toNNReal_mono (hBefore u huL).1 (hm hu)
  have hYr : ContinuousWithinAt (fun u => Y (θ u).toNNReal) (Ici t) t :=
    (hY (θ t).toNNReal).tendsto.comp hθ
  have hZ : (z : Mass) < Y (θ t).toNNReal := by
    have H : (z : ℝ) < (Y (θ t).toNNReal).toReal := by simpa [V,hL,θ] using hz
    exact (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top (hBefore t hL).2).mp (by simpa using H)
  have hNear : ∀ᶠ u : Time in 𝓝[≥] t, (u : Mass) < min a L :=
    nhdsWithin_le_nhds (ENNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds (lt_min ha hL)))
  have hb : ∀ᶠ u : Time in 𝓝[≥] t, (z : Mass) < Y (θ u).toNNReal :=
    hYr.eventually (lt_mem_nhds hZ)
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhdsWithin_iff.mp (hNear.and hb)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ)+ε by linarith)
  let r := Real.toNNReal (q : ℝ)
  have hr : (r : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (t.coe_nonneg.trans hq.le)
  have htr : t ≤ r := by rw [← NNReal.coe_le_coe,hr]; exact hq.le
  have hDist : r ∈ Metric.ball t ε := by
    rw [Metric.mem_ball,NNReal.dist_eq,hr,abs_of_nonneg (sub_nonneg.mpr hq.le)]
    linarith
  obtain ⟨hrM,hrZ⟩ := hBall ⟨hDist,htr⟩
  have hrL := hrM.trans_le (min_le_right _ _)
  have H := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top (hBefore r hrL).2).mpr hrZ
  refine ⟨q,hrM.trans_le (min_le_left _ _),?_⟩
  change (V r).2 = 0 ∧ (z : ℝ) < (V r).1
  dsimp only [V]
  rw [if_pos hrL]
  exact ⟨rfl,by simpa only [ENNReal.coe_toReal,θ] using H⟩
