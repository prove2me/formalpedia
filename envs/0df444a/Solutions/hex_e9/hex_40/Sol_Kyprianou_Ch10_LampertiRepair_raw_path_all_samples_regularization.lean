-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.raw_path_all_samples_regularization
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:51:09.377023+00:00
-- url     : https://prove2.me/submissions/8c8722a5-453a-45ed-9d68-8e06a4087b3a

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {D : Type*} [MeasurableSpace D] (P : Measure D)
    (X : ℝ≥0 → D → ℝ) (x : ℝ) (hX : ∀ t, Measurable (X t))
    (hGood : ∀ᵐ w ∂P, (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
      ∀ t : ℝ≥0, 0 < t → ∃ l : ℝ, Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 l) ∧ l ≤ X t w) :
    ∃ (Y Yleft : ℝ≥0 → D → ℝ),
      (∀ t, Measurable (Y t)) ∧ (∀ᵐ w ∂P, ∀ t, Y t w = X t w) ∧
      (∀ w t, ContinuousWithinAt (fun s => Y s w) (Ici t) t) ∧
      ∀ w (t : ℝ≥0), 0 < t →
        Tendsto (fun s => Y s w) (𝓝[<] t) (𝓝 (Yleft t w)) ∧ Yleft t w ≤ Y t w := by
  classical
  let G (w : D) : Prop := (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
    ∀ t : ℝ≥0, 0 < t → ∃ l : ℝ, Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 l) ∧ l ≤ X t w
  have hNull : P {w | ¬ G w} = 0 := ae_iff.mp hGood
  obtain ⟨N,hSub,hNm,hN⟩ := exists_measurable_superset_of_null hNull
  have hGN {w : D} (hw : w ∉ N) : G w := by
    by_contra hn
    exact hw (hSub hn)
  let Y (t : ℝ≥0) (w : D) := if w ∈ N then x else X t w
  let Yleft (t : ℝ≥0) (w : D) :=
    if ht : 0 < t then if hn : w ∈ N then x else Classical.choose ((hGN hn).2 t ht)
    else x
  refine ⟨Y,Yleft,fun t => measurable_const.piecewise hNm (hX t),?_,?_,?_⟩
  · have H : ∀ᵐ w ∂P, w ∉ N := ae_iff.mpr (by simpa using hN)
    exact H.mono fun w hw t => if_neg hw
  · intro w t
    by_cases hw : w ∈ N
    · simpa only [Y,if_pos hw] using (continuousWithinAt_const :
        ContinuousWithinAt (fun _ : ℝ≥0 => x) (Ici t) t)
    · simpa only [Y,if_neg hw] using (hGN hw).1 t
  · intro w t ht
    by_cases hw : w ∈ N
    · simp [Y,Yleft,hw,ht,tendsto_const_nhds]
    · simpa only [Y,Yleft,if_neg hw,dif_pos ht,dif_neg hw] using
        Classical.choose_spec ((hGN hw).2 t ht)

