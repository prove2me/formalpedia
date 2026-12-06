-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.mckeanPathHorizonGeometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T21:53:46.154219+00:00
-- url     : https://prove2.me/submissions/fc208cbe-6e84-48ec-a6a7-957d707cc93e

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Theorems.hex_ff.hex_34.Thm_Kyprianou_Ch09_McKean_compactAndDriftPathBounds
import Theorems.hex_9f.hex_ef.Thm_Kyprianou_Ch09_McKean_actualHorizonPushforward
import Theorems.hex_f8.hex_39.Thm_Kyprianou_Ch09_McKean_positiveRateExponentialHorizonFinite
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal Topology
set_option autoImplicit false

/-- Under the genuine product horizon law, the original path starts at
zero, all compact running infima are bounded, and the actual possibly
infinite horizon remains positive with a finite lower bound. -/
theorem solution {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q : ℝ)
    (hX : SourceModel P X F) (hClock : AEMeasurable e ν)
    (hDomain : McKeanDomain P ν X q e) :
    let M := ν.map e
    let Y := fun ω t => X t ω
    ∀ᵐ p : Ω × WithTop ℝ≥0 ∂(P.prod M),
      Y p.1 0 = 0 ∧ (∀ s, ContinuousWithinAt (Y p.1) (Ici s) s) ∧
      (∀ d : ℝ≥0, BddBelow {y : ℝ | ∃ s : ℝ≥0, s ≤ d ∧ y = Y p.1 s}) ∧
      0 < p.2 ∧ BddBelow (Y p.1 '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ p.2}) := by
  intro M Y
  obtain ⟨hMprob,hM⟩ := Kyprianou.Ch09.McKean.actualHorizonPushforward ν q e hClock hDomain.1
  haveI : IsProbabilityMeasure M := hMprob
  have hc : ∀ᵐ ω ∂P, (∀ s, ContinuousWithinAt (Y ω) (Ici s) s) ∧
      (∀ d : ℝ≥0, BddBelow {y : ℝ | ∃ s : ℝ≥0, s ≤ d ∧ y = Y ω s}) ∧
      (Tendsto (Y ω) atTop atTop → BddBelow (range (Y ω))) := by
    filter_upwards [hX.1.cadlag_ae] with ω hω
    have hR (t : ℝ≥0) := (hω t).1
    have hL (t : ℝ≥0) := (hω t).2
    obtain ⟨hC,hUp,_⟩ := Kyprianou.Ch09.McKean.compactAndDriftPathBounds (Y ω) hR hL
    refine ⟨hR,fun d => ?_,hUp⟩
    have hE : {y : ℝ | ∃ s : ℝ≥0, s ≤ d ∧ y = Y ω s} = Y ω '' Icc 0 d := by
      ext y
      simp only [mem_ofPred_eq, mem_image, mem_Icc, zero_le, true_and]
      exact exists_congr fun s => ⟨fun h => ⟨h.1,h.2.symm⟩, fun h => ⟨h.1,h.2.symm⟩⟩
    rw [hE]
    exact (hC d).1
  rcases hDomain.2 with hq | ⟨hq,hUp⟩
  · have hPos := Kyprianou.Ch09.McKean.positiveRateExponentialHorizonFinite M q hq hM
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc,
      Measure.quasiMeasurePreserving_snd.ae hPos] with p hp hT
    refine ⟨congrFun hX.1.start_zero _,hp.1,hp.2.1,hT.1,?_⟩
    generalize h : p.2 = R at *
    induction R using WithTop.recTopCoe with
    | top => exact (hT.2 rfl).elim
    | coe T =>
      have hE : Y p.1 '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0)} =
          {y : ℝ | ∃ s : ℝ≥0, s ≤ T ∧ y = Y p.1 s} := by
        ext y
        simp only [mem_image, mem_ofPred_eq, WithTop.coe_le_coe]
        exact exists_congr fun s => ⟨fun h => ⟨h.1,h.2.symm⟩, fun h => ⟨h.1,h.2.symm⟩⟩
      rw [hE]
      exact hp.2.1 T
  · have hEtop : ∀ᵐ η ∂ν, e η = ⊤ := by
      rcases hDomain.1 with hzero | ⟨hq',_⟩
      · exact hzero.2
      · exact (hq'.ne' hq).elim
    have hMtop : ∀ᵐ r ∂M, r = ⊤ :=
      (ae_map_iff hClock (measurableSet_singleton _)).mpr hEtop
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc,
      Measure.quasiMeasurePreserving_fst.ae hUp, Measure.quasiMeasurePreserving_snd.ae hMtop]
      with p hp hd ht
    exact ⟨congrFun hX.1.start_zero _,hp.1,hp.2.1,
      ht ▸ WithTop.coe_lt_top (0 : ℝ≥0),
      (hp.2.2 hd).mono (image_subset_range _ _)⟩
