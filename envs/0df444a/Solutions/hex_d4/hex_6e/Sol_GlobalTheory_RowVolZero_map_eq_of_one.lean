-- Prove2me | solution 1 for GlobalTheory.RowVolZero.map_eq_of_one
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:33:38.262624+00:00
-- url     : https://prove2.me/submissions/9a71fee7-c92f-42f5-bf5a-f4a287609687

import Mathlib.MeasureTheory.Measure.Haar.Unique
set_option autoImplicit false
open MeasureTheory

theorem solution {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H]
    (e : H ≃ₜ* G) (ν : Measure G) [ν.IsHaarMeasure] (μ : Measure H) [μ.IsHaarMeasure] (S : Set G)
    (hS : ν S = 1) (hS' : μ (e ⁻¹' S) = 1) : ν = μ.map e := by
  let : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  have hmap : μ.map e S = 1 := by
    change μ.map e.toHomeomorph.toMeasurableEquiv S = 1
    rw [e.toHomeomorph.toMeasurableEquiv.map_apply]
    exact hS'
  have h := Measure.isMulLeftInvariant_eq_smul ν (μ.map e)
  have hfactor : Measure.haarScalarFactor ν (μ.map e) = 1 := by
    have heq := congrArg (fun m : Measure G => m S) h
    change ν S = (Measure.haarScalarFactor ν (μ.map e) • μ.map e) S at heq
    apply ENNReal.coe_injective
    simpa only [hS, Measure.smul_apply, hmap, ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.coe_one] using heq.symm
  simpa only [hfactor, one_smul] using h
