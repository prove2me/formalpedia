-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.zero_splice_history_observability_from_coordinate_versions
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:54:00.26783+00:00
-- url     : https://prove2.me/submissions/bf60769e-d0f8-49d4-b9f6-414f3ff1acd4

import Mathlib.Probability.Process.Filtration
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (H V : ℝ≥0 → Ω → ℝ≥0∞)
    (had : ∀ s, Measurable[F s] (V s))
    (hV : ∀ s, V s =ᵐ[P] H s)
    (L : Ω → ℝ≥0∞)
    (hL : ∀ᵐ w ∂P, ∀ s : ℝ≥0, H s w = 0 ↔ L w ≤ (s : ℝ≥0∞))
    (a : ℝ≥0) :
    ∃ B : Set Ω, MeasurableSet[F a] B ∧
        ∀ᵐ w ∂P, w ∈ B ↔ (a : ℝ≥0∞) ≤ L w := by
  let r (q : ℚ) : ℝ≥0 := Real.toNNReal q
  let E (q : ℚ) := if r q < a then {w | V (r q) w = 0} else ∅
  let B := (⋃ q : ℚ, E q)ᶜ
  have hm (q : ℚ) : MeasurableSet[F a] (E q) := by
    by_cases h : r q < a
    · simp only [E, h, if_pos]
      exact F.mono h.le _ (had (r q) (measurableSet_singleton 0))
    · simp [E,h]
  refine ⟨B,(MeasurableSet.iUnion hm).compl,?_⟩
  have hAll : ∀ᵐ w ∂P, ∀ q : ℚ, V (r q) w = H (r q) w :=
    ae_all_iff.mpr (fun q => hV (r q))
  filter_upwards [hAll,hL] with w hW hQ
  change w ∉ (⋃ q : ℚ, E q) ↔ _
  suffices hh : w ∈ (⋃ q : ℚ, E q) ↔ L w < (a : ℝ≥0∞) by
    rw [hh,not_lt]
  simp only [mem_iUnion]
  constructor
  · rintro ⟨q,hq⟩
    by_cases h : r q < a
    · have hZ : H (r q) w = 0 := by simpa [E,h,hW q] using hq
      exact ((hQ (r q)).mp hZ).trans_lt (ENNReal.coe_lt_coe.mpr h)
    · simp [E,h] at hq
  · intro h
    obtain ⟨q,_,h₁,h₂⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
    have hq : r q < a := ENNReal.coe_lt_coe.mp h₂
    exact ⟨q,by simp [E,hq,hW q,(hQ (r q)).mpr h₁.le]⟩
