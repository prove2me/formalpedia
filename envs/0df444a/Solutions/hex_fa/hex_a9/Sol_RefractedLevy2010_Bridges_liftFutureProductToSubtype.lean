-- Prove2me | solution 1 for RefractedLevy2010.Bridges.liftFutureProductToSubtype
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:45:37.633104+00:00
-- url     : https://prove2.me/submissions/1826ee64-5ac2-41b8-993e-db42b5d82c54

import Mathlib
open MeasureTheory Set
noncomputable section

theorem solution {Ω H Z : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace Z]
    (P : Measure Ω) [IsFiniteMeasure P] (S : Set Z) (Q : Measure S) [IsFiniteMeasure Q]
    (B : Ω → H) (Y : Ω → S) (hB : Measurable B) (hY : Measurable Y)
    (hL : P.map (fun ω => (B ω,(Y ω).1)) =
      (P.map B).prod (Q.map (Subtype.val : S → Z))) :
    P.map (fun ω => (B ω,Y ω)) = (P.map B).prod Q := by
  apply Measure.ext_prod
  intro A E hA hE
  obtain ⟨D,hD,rfl⟩ := hE
  have hMeas : Measurable (Subtype.val : S → Z) := measurable_subtype_coe
  have h := congrArg (fun μ : Measure (H × Z) => μ (A ×ˢ D)) hL
  have hM : Measurable (fun ω => (B ω,(Y ω).1)) := hB.prodMk (hMeas.comp hY)
  rw [Measure.map_apply hM (hA.prod hD),
    Measure.prod_prod,Measure.map_apply hMeas hD] at h
  rw [Measure.map_apply (hB.prodMk hY) (hA.prod (measurable_subtype_coe hD)),Measure.prod_prod]
  exact h
