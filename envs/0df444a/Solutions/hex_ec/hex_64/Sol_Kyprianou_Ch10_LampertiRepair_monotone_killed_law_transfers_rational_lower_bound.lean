-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.monotone_killed_law_transfers_rational_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:22:10.147888+00:00
-- url     : https://prove2.me/submissions/d2bc1d49-5eaf-477e-9cae-1b38e24aa47e

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω ξ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    (P : Measure Ω) (Q : Measure ξ) (V : Ω → ℝ≥0 → ℝ × ℝ) (hV : Measurable V)
    (X : ℝ≥0 → ξ → ℝ) (ζ : ξ → ℝ≥0∞)
    (x : ℝ)
    (hG : Measurable (fun z : ξ => fun t : ℝ≥0 =>
      if (t : ℝ≥0∞) < ζ z then ((X t z,0) : ℝ × ℝ) else (0,1)))
    (hEq : P.map V = Q.map (fun z : ξ => fun t : ℝ≥0 =>
      if (t : ℝ≥0∞) < ζ z then ((X t z,0) : ℝ × ℝ) else (0,1)))
    (hMono : ∀ᵐ z ∂Q, X 0 z = x ∧ Monotone (fun t => X t z)) :
    ∀ᵐ w ∂P, ∀ q : ℚ, (V w (Real.toNNReal (q : ℝ))).2 = 0 →
      x ≤ (V w (Real.toNNReal (q : ℝ))).1 := by
  let G (z : ξ) (t : ℝ≥0) : ℝ × ℝ :=
    if (t : ℝ≥0∞) < ζ z then (X t z,0) else (0,1)
  have each (q : ℚ) : ∀ᵐ w ∂P, (V w (Real.toNNReal (q : ℝ))).2 = 0 →
      x ≤ (V w (Real.toNNReal (q : ℝ))).1 := by
    let r := Real.toNNReal (q : ℝ)
    let B : Set (ℝ≥0 → ℝ × ℝ) := {u | (u r).2 = 0 → x ≤ (u r).1}
    have hB : MeasurableSet B := by
      have e : B = {u | (u r).2 = 0}ᶜ ∪ {u | x ≤ (u r).1} := by
        ext u
        exact imp_iff_not_or
      rw [e]
      exact ((measurable_snd.comp (measurable_pi_apply r)) (measurableSet_singleton 0)).compl.union
        (measurableSet_le measurable_const (measurable_fst.comp (measurable_pi_apply r)))
    have hh : ∀ᵐ z ∂Q, G z ∈ B := by
      filter_upwards [hMono] with z hz
      by_cases h : (r : ℝ≥0∞) < ζ z
      · have hb := hz.2 (zero_le : (0 : ℝ≥0) ≤ r)
        intro _; simpa [G,h,← hz.1] using hb
      · simp [B,G,h]
    have hoop := (ae_map_iff hG.aemeasurable hB).mpr hh
    rw [← hEq] at hoop
    exact (ae_map_iff hV.aemeasurable hB).mp hoop
  exact ae_all_iff.mpr each
