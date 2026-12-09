-- Prove2me | solution 1 for Noba2021.Bridges.commonStieltjesCorrection
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:34:21.867285+00:00
-- url     : https://prove2.me/submissions/e08c4c6b-5604-4ea6-ab5a-1b9065059884

import Mathlib
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution (A : StieltjesFunction ℝ) (μ : Measure ℝ) (hμ : μ ≤ A.measure)
    (c t : ℝ) :
    let m (u : ℝ) := (μ (Ioc c u)).toReal
    MonotoneOn (fun u => A u - m u) (Icc c t) := by
  dsimp only
  let m (u : ℝ) := (μ (Ioc c u)).toReal
  have hf (u v : ℝ) : μ (Ioc u v) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (Measure.le_iff.mp hμ _ measurableSet_Ioc)
    rw [A.measure_Ioc]
    exact ENNReal.ofReal_ne_top
  intro u hu v hv huv
  change A u - m u ≤ A v - m v
  have hcu : c ≤ u := hu.1
  have he : μ (Ioc c v) = μ (Ioc c u) + μ (Ioc u v) := by
    rw [← Ioc_union_Ioc_eq_Ioc hcu huv,
      measure_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
  have hm : m v = m u + (μ (Ioc u v)).toReal := by
    dsimp [m]
    rw [he,ENNReal.toReal_add (hf c u) (hf u v)]
  have hle : (μ (Ioc u v)).toReal ≤ A v - A u := by
    have hh := Measure.le_iff.mp hμ (Ioc u v) measurableSet_Ioc
    rw [A.measure_Ioc] at hh
    simpa [sub_nonneg.mpr (A.mono huv)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  linarith
