-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.shifted_future_trace_product_lift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:16:30.670897+00:00
-- url     : https://prove2.me/submissions/f2ee4c0f-ca2e-4eb2-83cb-c490ec5c1609

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Prod

set_option autoImplicit false
open Set MeasureTheory

theorem solution {Ω Ω' A E : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace A] [MeasurableSpace E] {S : Set E}
    (μ : Measure Ω) [SFinite μ] (P : Measure Ω') [SFinite P]
    (H : Ω → A) (Y : Ω → S) (X : Ω' → S)
    (hH : Measurable H) (hY : Measurable Y) (hX : Measurable X)
    (h : Measure.map (fun w => (H w, (Y w : E))) μ =
      (Measure.map H μ).prod (Measure.map (fun w => (X w : E)) P)) :
    Measure.map (fun w => (H w, Y w)) μ =
      (Measure.map H μ).prod (Measure.map X P) := by
  let J := Prod.map (id : A → A) (Subtype.val : S → E)
  have hJ : Measurable J := measurable_id.prodMap measurable_subtype_coe
  have hp : MeasurableSpace.comap J (inferInstance : MeasurableSpace (A × E)) =
      (inferInstance : MeasurableSpace (A × S)) := by
    unfold J
    rw [Prod.instMeasurableSpace, MeasurableSpace.comap_prodMap, MeasurableSpace.comap_id]
    rfl
  let M := Measure.map (fun w => (H w, Y w)) μ
  let N := (Measure.map H μ).prod (Measure.map X P)
  have hm : Measure.map J M = Measure.map J N := by
    unfold M N
    rw [Measure.map_map hJ (hH.prodMk hY), ← Measure.map_prod_map _ _ measurable_id measurable_subtype_coe,
      Measure.map_id, Measure.map_map measurable_subtype_coe hX]
    exact h
  apply Measure.ext
  intro B hB
  have hB' : @MeasurableSet (A × S) (MeasurableSpace.comap J
      (inferInstance : MeasurableSpace (A × E))) B := hp.symm ▸ hB
  obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB'
  change M (J ⁻¹' C) = N (J ⁻¹' C)
  rw [← Measure.map_apply hJ hC, ← Measure.map_apply hJ hC, hm]
