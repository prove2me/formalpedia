-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.actual_encoded_population_upper_visible
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T12:20:15.632788+00:00
-- url     : https://prove2.me/submissions/ef1b4baa-a454-47d4-8274-426c0160c97c

import Theorems.hex_f4.hex_b9.Thm_Kyprianou_Ch10_LampertiRepair_actual_reverse_upper_observations_are_rationally_visible
import Theorems.hex_6d.hex_53.Thm_Kyprianou_Ch10_LampertiRepair_actual_source_reverse_endpoint_geometry
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Theorems.hex_0d.hex_e6.Thm_Kyprianou_Ch10_LampertiRepair_occupation_clock_remains_in_budget_at_or_before_inverse
import Theorems.hex_df.hex_c7.Thm_Kyprianou_Ch10_LampertiRepair_actual_population_occupation_tails_after_endpoint

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem readout_at_actual_reverse_occupation_inverse {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω)
    (hAbs : ∀ a b : Time, a ≤ b → Y.process a w = 0 → Y.process b w = 0)
    (t : Time) :
    let a := Clock.inverse (Clock.occupation Y.process w) (t : Mass)
    let U := if a = ⊤ then 0 else Y.process a.toNNReal w
    lampertiReverse Y w t = if U = 0 ∨ U = ⊤ then none else some U.toReal := by
  let A := Clock.occupation Y.process w
  let a := Clock.inverse A (t : Mass)
  by_cases h : a = ⊤
  · simp [lampertiReverse,a,A,h]
  · have hA : A a.toNNReal ≤ (t : Mass) :=
      Kyprianou.Ch10.LampertiRepair.occupation_clock_remains_in_budget_at_or_before_inverse
        Y.process w _ _ (by rw [ENNReal.coe_toNNReal h])
    have hn : Y.process a.toNNReal w ≠ 0 := by
      intro hz
      have hw : ∀ s ≥ a.toNNReal, Y.process s w = Y.process a.toNNReal w := by
        intro s hs
        rw [hAbs _ _ hs hz,hz]
      have hFlat := (Kyprianou.Ch10.LampertiRepair.actual_population_occupation_tails_after_endpoint
        Y.process w a.toNNReal hw).1 hz
      have hBound (s : Time) : A s ≤ (t : Mass) := by
        by_cases hs : s ≤ a.toNNReal
        · exact (lintegral_mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hs))).trans hA
        · exact (hFlat s (le_of_not_ge hs)).trans_le hA
      have he : {v : Mass | v ≠ ⊤ ∧ (t : Mass) < A v.toNNReal} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ hv => hv.2.not_ge (hBound _)
      exact h (by change sInf {v : Mass | v ≠ ⊤ ∧ (t : Mass) < A v.toNNReal} = ⊤; rw [he,sInf_empty])
    change (if a = ⊤ then none else if Y.process a.toNNReal w = ⊤ then none
      else some (Y.process a.toNNReal w).toReal) =
      let u := if a = ⊤ then 0 else Y.process a.toNNReal w
      if u = 0 ∨ u = ⊤ then none else some u.toReal
    simp only [h,if_false,hn,false_or]

private theorem stopped_shape_from_actual_endpoint {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (L : Mass)
    (Z : Bool)
    (hBefore : ∀ t : Time, (t : Mass) < L →
      let θ := Clock.inverse (Clock.occupation Y.process w) (t : Mass)
      let U := if θ = ⊤ then 0 else Y.process θ.toNNReal w
      U ≠ 0 ∧ U ≠ ⊤)
    (hAfter : ∀ t : Time, L ≤ (t : Mass) →
      let θ := Clock.inverse (Clock.occupation Y.process w) (t : Mass)
      let U := if θ = ⊤ then 0 else Y.process θ.toNNReal w
      U = if Z then 0 else ⊤)
    (hRead : ∀ t : Time,
      let θ := Clock.inverse (Clock.occupation Y.process w) (t : Mass)
      let U := if θ = ⊤ then 0 else Y.process θ.toNNReal w
      lampertiReverse Y w t = if U = 0 ∨ U = ⊤ then none else some U.toReal) :
    (∀ t : Time, (t : Mass) < L →
      Clock.inverse (Clock.occupation Y.process w) (t : Mass) ≠ ⊤ ∧
        Y.process (Clock.inverse (Clock.occupation Y.process w) (t : Mass)).toNNReal w ≠ ⊤) ∧
    ∀ t : Time, encodeKilled (lampertiReverse Y w t) =
      if (t : Mass) < L then
        ((Y.process (Clock.inverse (Clock.occupation Y.process w) (t : Mass)).toNNReal w).toReal,0)
      else (0,1) := by
  let θ (t : Time) := Clock.inverse (Clock.occupation Y.process w) (t : Mass)
  let U (t : Time) := if θ t = ⊤ then 0 else Y.process (θ t).toNNReal w
  have E (t : Time) (ht : (t : Mass) < L) :
      θ t ≠ ⊤ ∧ Y.process (θ t).toNNReal w ≠ ⊤ := by
    have H : U t ≠ 0 ∧ U t ≠ ⊤ := hBefore t ht
    have e : θ t ≠ ⊤ := by intro h; exact H.1 (if_pos h)
    exact ⟨e,by simpa only [U,e,if_false] using H.2⟩
  refine ⟨E,?_⟩
  intro t
  have H : lampertiReverse Y w t = if U t = 0 ∨ U t = ⊤ then none else some (U t).toReal := hRead t
  change _ = if (t : Mass) < L then ((Y.process (θ t).toNNReal w).toReal,0) else (0,1)
  by_cases ht : (t : Mass) < L
  · have H' : U t ≠ 0 ∧ U t ≠ ⊤ := hBefore t ht
    rw [H,if_neg (not_or.mpr H'),if_pos ht]
    simp [U,(E t ht).1,encodeKilled]
  · have H' : U t = if Z then 0 else ⊤ := hAfter t (le_of_not_gt ht)
    cases Z <;> simp [H,H',ht,encodeKilled]

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (hID : HasIdentifiedMechanism Y T)
    (x : Time) (hx : 0 < x)
    (hAbs : ∀ᵐ w ∂Y.law x, ∀ s t : Time, s ≤ t → Y.process s w = 0 → Y.process t w = 0) :
    ∀ᵐ w ∂Y.law x, ∃ L : Mass,
      let V (t : Time) := encodeKilled (lampertiReverse Y w t)
      (∀ t : Time, (V t).2 ≠ 0 ↔ L ≤ (t : Mass)) ∧
      ∀ (z t : Time) (b : Mass), (V t).2 = 0 → (z : ℝ) < (V t).1 → (t : Mass) < b →
        ∃ r : ℚ, (Real.toNNReal (r : ℝ) : Mass) < b ∧
          (V (Real.toNNReal (r : ℝ))).2 = 0 ∧
          (z : ℝ) < (V (Real.toNNReal (r : ℝ))).1 := by
  let e (w : Ω) : Mass := sInf {t : Mass | t ≠ ⊤ ∧ (Y.process t.toNNReal w = 0 ∨ Y.process t.toNNReal w = ⊤)}
  let L (w : Ω) : Mass := if e w = ⊤ then Progeny.total Y.process w else Clock.occupation Y.process w (e w).toNNReal
  let Z (w : Ω) : Bool := !decide (e w ≠ ⊤ ∧ Y.process (e w).toNNReal w = ⊤)
  have hGeom := Kyprianou.Ch10.LampertiRepair.actual_source_reverse_endpoint_geometry Y hB hM hY T hID x hx
  filter_upwards [hGeom,hAbs,hY x] with w hw ha hRight
  have hb : ∀ t : Time, (t : Mass) < L w →
      let θ := Clock.inverse (Clock.occupation Y.process w) (t : Mass)
      let U := if θ = ⊤ then 0 else Y.process θ.toNNReal w
      U ≠ 0 ∧ U ≠ ⊤ := hw.2.1
  have hc : ∀ t : Time, L w ≤ (t : Mass) →
      let θ := Clock.inverse (Clock.occupation Y.process w) (t : Mass)
      let U := if θ = ⊤ then 0 else Y.process θ.toNNReal w
      U = if Z w then 0 else ⊤ := hw.2.2
  obtain ⟨hb',hV⟩ := stopped_shape_from_actual_endpoint Y w (L w) (Z w) hb hc
    (readout_at_actual_reverse_occupation_inverse Y w ha)
  refine ⟨L w,?_,?_⟩
  · intro t
    change (encodeKilled (lampertiReverse Y w t)).2 ≠ 0 ↔ L w ≤ (t : Mass)
    rw [hV]
    by_cases h : (t : Mass) < L w
    · simp [h,not_le_of_gt h]
    · simp [h,le_of_not_gt h]
  · intro z
    simpa only [hV] using Kyprianou.Ch10.LampertiRepair.actual_reverse_upper_observations_are_rationally_visible
      (fun t => Y.process t w) (Clock.occupation Y.process w) (L w) z hRight.1 hb'
