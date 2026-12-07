-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.stopped_path_law_lifts_to_observed_subtype
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:22:07.068539+00:00
-- url     : https://prove2.me/submissions/61679872-5a90-4624-998a-bb2fd1d90250

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Prod

open MeasureTheory Set
set_option autoImplicit false

theorem solution {Ω S V K : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace V] [MeasurableSpace K] (C : Set V)
    (R : Measure Ω) (M : Measure S) [IsFiniteMeasure M]
    (Q : Measure C) [IsProbabilityMeasure Q] (E : Measure K) [IsProbabilityMeasure E]
    (H : Ω → S) (W : Ω → C) (k : Ω → K)
    (hH : Measurable H) (hW : Measurable W) (hk : Measurable k)
    (hJ : R.map (fun w => ((H w,(W w : V)),k w)) =
      (M.prod (Q.map (Subtype.val : C → V))).prod E) :
    R.map (fun w => ((H w,W w),k w)) = (M.prod Q).prod E := by
  let d : (S × C) × K → (S × V) × K :=
    Prod.map (Prod.map id (Subtype.val : C → V)) id
  have hd : Measurable d := (measurable_id.prodMap measurable_subtype_coe).prodMap measurable_id
  have heq : MeasurableSpace.comap d inferInstance = (inferInstance : MeasurableSpace ((S × C) × K)) := by
    change MeasurableSpace.comap (Prod.map (Prod.map id (Subtype.val : C → V)) id) _ = _
    simp only [Prod.instMeasurableSpace,MeasurableSpace.comap_prodMap,MeasurableSpace.comap_id]
    try rfl
  have hd_inj : Function.Injective (fun J : Measure ((S × C) × K) => J.map d) := by
    intro P Q' h
    ext A hA
    have H' : MeasurableSet[MeasurableSpace.comap d inferInstance] A := by rwa [heq]
    obtain ⟨B,hB,rfl⟩ := MeasurableSpace.measurableSet_comap.1 H'
    exact (Measure.map_apply hd hB).symm.trans
      ((congrArg (fun J : Measure ((S × V) × K) => J B) h).trans (Measure.map_apply hd hB))
  let G := fun w => ((H w,W w),k w)
  have hG : Measurable G := (hH.prodMk hW).prodMk hk
  apply hd_inj
  change (R.map G).map d = ((M.prod Q).prod E).map d
  rw [Measure.map_map hd hG]
  change R.map (fun w => ((H w,(W w : V)),k w)) = ((M.prod Q).prod E).map d
  rw [hJ]
  unfold d
  rw [← Measure.map_prod_map _ _ (measurable_id.prodMap measurable_subtype_coe) measurable_id,
    ← Measure.map_prod_map _ _ measurable_id measurable_subtype_coe, Measure.map_id, Measure.map_id]
