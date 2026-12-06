-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.mckeanActualKilledInfimum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T21:52:08.596058+00:00
-- url     : https://prove2.me/submissions/33390e79-0f2b-49da-abb6-90cb77e3016e

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Theorems.hex_ff.hex_34.Thm_Kyprianou_Ch09_McKean_compactAndDriftPathBounds
import Theorems.hex_3f.hex_22.Thm_Kyprianou_Ch09_McKean_rawExtendedInfimum
import Theorems.hex_9f.hex_ef.Thm_Kyprianou_Ch09_McKean_actualHorizonPushforward
import Theorems.hex_f8.hex_39.Thm_Kyprianou_Ch09_McKean_positiveRateExponentialHorizonFinite
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q K : ℝ)
    (hX : SourceModel P X F) (hClock : AEMeasurable e ν)
    (hK : 0 < K) (hDomain : McKeanDomain P ν X q e) :
    AEMeasurable (fun p : Ω × E => pathInfAt X (e p.2) p.1) (P.prod ν) ∧
    (∀ᵐ p : Ω × E ∂(P.prod ν), pathInfAt X (e p.2) p.1 ≤ 0) := by
  let Y := fun ω t => X t ω
  have hZero (ω : Ω) : Y ω 0 = 0 := congrFun hX.1.start_zero ω
  have hComp : ∀ᵐ ω ∂P,
      (∀ t, ContinuousWithinAt (Y ω) (Ici t) t) ∧
      (∀ T : ℝ≥0, BddBelow {y : ℝ | ∃ t : ℝ≥0, t ≤ T ∧ y = Y ω t}) ∧
      (Tendsto (Y ω) atTop atTop → BddBelow (range (Y ω))) := by
    filter_upwards [hX.1.cadlag_ae] with ω hω
    have hR (t : ℝ≥0) : ContinuousWithinAt (Y ω) (Ici t) t := (hω t).1
    have hL (t : ℝ≥0) : ∃ l, Tendsto (Y ω) (𝓝[Iio t] t) (𝓝 l) := (hω t).2
    obtain ⟨hB,hUp,_⟩ := Kyprianou.Ch09.McKean.compactAndDriftPathBounds (Y ω) hR hL
    refine ⟨hR,fun T => ?_, hUp⟩
    have hE : {y : ℝ | ∃ t : ℝ≥0, t ≤ T ∧ y = Y ω t} = Y ω '' Icc 0 T := by
      ext y
      simp only [mem_ofPred_eq, mem_image, mem_Icc, zero_le, true_and]
      exact exists_congr fun t => ⟨fun h => ⟨h.1,h.2.symm⟩, fun h => ⟨h.1,h.2.symm⟩⟩
    rw [hE]
    exact (hB T).1
  have hH : ∀ᵐ p : Ω × E ∂(P.prod ν), BddBelow
      (Y p.1 '' {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ e p.2}) := by
    rcases hDomain.2 with hq | ⟨hq,hDrift⟩
    · obtain ⟨hMprob,hMLaw⟩ := Kyprianou.Ch09.McKean.actualHorizonPushforward ν q e hClock hDomain.1
      haveI : IsProbabilityMeasure (ν.map e) := hMprob
      have hFin : ∀ᵐ η ∂ν, e η ≠ ⊤ := ae_of_ae_map hClock
        ((Kyprianou.Ch09.McKean.positiveRateExponentialHorizonFinite (ν.map e) q hq hMLaw).mono
          fun _ h => h.2)
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hComp,
        Measure.quasiMeasurePreserving_snd.ae hFin] with p hp he
      generalize hT : e p.2 = T at *
      induction T using WithTop.recTopCoe with
      | top => exact (he rfl).elim
      | coe T =>
        have hEq : Y p.1 '' {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0)} =
            {y : ℝ | ∃ t : ℝ≥0, t ≤ T ∧ y = Y p.1 t} := by
          ext y
          simp only [mem_image, mem_ofPred_eq, WithTop.coe_le_coe]
          exact exists_congr fun t => ⟨fun h => ⟨h.1,h.2.symm⟩, fun h => ⟨h.1,h.2.symm⟩⟩
        rw [hEq]
        exact hp.2.1 T
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hComp,
        Measure.quasiMeasurePreserving_fst.ae hDrift] with p hp hd
      exact (hp.2.2 hd).mono (image_subset_range _ _)
  obtain ⟨J,hJM,hJ⟩ := Kyprianou.Ch09.McKean.rawExtendedInfimum
  have hY : Measurable Y := by
    apply measurable_pi_lambda
    intro t
    have hXf : Measurable[F t] (X t) := by
      apply Measurable.of_comap_le
      rw [hX.2.1 t]
      apply le_sup_of_le_left
      unfold PerfCorrMSQ.natFiltr
      exact le_iSup_of_le t (le_iSup_of_le le_rfl le_rfl)
    exact hXf.mono (F.le t) le_rfl
  refine ⟨?_,?_⟩
  · apply (hJM.comp_aemeasurable (hY.aemeasurable.comp_fst.prodMk hClock.comp_snd)).congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hComp,hH] with p hp hb
    exact hJ (Y p.1) (hZero _) hp.1 hp.2.1 _ hb
  · filter_upwards [hH] with p hb
    exact csInf_le hb ⟨0,(show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ e p.2 from bot_le),hZero p.1⟩
