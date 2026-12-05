-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.levyRestartInfimumReflectedOccupationRewardV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:31:59.55813+00:00
-- url     : https://prove2.me/submissions/1b2779d4-246b-4732-bfa6-2a339173df24

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_9a.hex_75.Thm_Kyprianou_Ch08_StageB_levyRestartBoundedStoppedRewardV1
import Theorems.hex_6d.hex_af.Thm_Kyprianou_Ch08_StageB_borelInfimumReflectedStateFromDenseSamplesV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem restartOccupationBoundBelow (f : ℝ≥0 → ℝ) (hf : IsCadlag f) (T : ℝ≥0) :
    BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ T ∧ z = f s} := by
  have hn : IsCadlag (fun s => -f s) := by
    intro t
    obtain ⟨y, hy⟩ := (hf t).2
    exact ⟨(hf t).1.neg, ⟨-y, hy.neg⟩⟩
  obtain ⟨B, hB⟩ := Kyprianou.Ch01.cadlag_runningSup_bddAbove (fun s => -f s) hn T
  refine ⟨-B, ?_⟩
  rintro z ⟨s, hs, rfl⟩
  have hb : -f s ≤ B := hB ⟨s, hs, rfl⟩
  linarith only [hb]

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (hXm : ∀ t, Measurable (X t)) (τ : Ω → WithTop ℝ≥0) (hτ : MeasureTheory.IsStoppingTime F τ)
    (H : Ω → ℝ) (hH : Measurable[hτ.measurableSpace] H)
    (hHB : ∀ ω, 0 ≤ H ω ∧ H ω ≤ 1) (hHz : ∀ ω, τ ω = ⊤ → H ω = 0)
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (x : ℝ) (hx : 0 ≤ x)
    (A : Set ℝ) (hA : MeasurableSet A) :
    let r (ω : Ω) := (τ ω).untopD 0
    let L (ω : Ω) := (ν {t | reflectAtInf (fun u w => X (r ω + u) w - X (r ω) w)
      x t ω ∈ A}).toReal
    let Q (ω : Ω) := (ν {t | reflectAtInf X x t ω ∈ A}).toReal
    Integrable (fun ω => H ω * L ω) P ∧ Integrable Q P ∧
      (∫ ω, H ω * L ω ∂P) = (∫ ω, H ω ∂P) * (∫ ω, Q ω ∂P) := by
  let d := TopologicalSpace.denseSeq ℝ≥0
  obtain ⟨E, hE, hEval⟩ := borelInfimumReflectedStateFromDenseSamplesV1 d
    (TopologicalSpace.denseRange_denseSeq _) x hx
  let J : Set ((ℝ≥0 → ℝ) × ℝ≥0) :=
    {p | E (p.2, fun k => p.1 (d k)) ∈ A}
  have hJ : MeasurableSet J :=
    (hE.comp (measurable_snd.prodMk ((measurable_pi_lambda _ fun k =>
      measurable_pi_apply (d k)).comp measurable_fst))) hA
  let R (f : ℝ≥0 → ℝ) : ℝ := (ν (Prod.mk f ⁻¹' J)).toReal
  have hRm : Measurable R := (measurable_measure_prodMk_left hJ).ennreal_toReal
  have hRb (f : ℝ≥0 → ℝ) : 0 ≤ R f ∧ R f ≤ 1 := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    simpa only [R, ENNReal.toReal_one] using ENNReal.toReal_mono (ENNReal.one_ne_top)
      ((measure_mono (subset_univ _)).trans_eq (measure_univ (μ := ν)))
  have hSpec (f : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt f (Ici t) t)
      (hb : ∀ t, BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = f s}) :
      R f = (ν {t | reflectAtInf (fun s (_ : Unit) => f s) x t () ∈ A}).toReal := by
    unfold R
    congr 2
    ext t
    simpa only [J, mem_preimage, mem_ofPred_eq] using Iff.of_eq
      (congrArg (fun y : ℝ => y ∈ A) (hEval f hrc hb t))
  have hh := levyRestartBoundedStoppedRewardV1 P F X hX hF hXm τ hτ H hH hHB hHz R hRm hRb
  let r (ω : Ω) := (τ ω).untopD 0
  let Y (ω : Ω) (t : ℝ≥0) := X (r ω + t) ω - X (r ω) ω
  let L (ω : Ω) := (ν {t | reflectAtInf (fun u w => X (r ω + u) w - X (r ω) w)
      x t ω ∈ A}).toReal
  let Q (ω : Ω) := (ν {t | reflectAtInf X x t ω ∈ A}).toReal
  have hL : (fun ω => H ω * R (Y ω)) =ᵐ[P] (fun ω => H ω * L ω) := by
    filter_upwards [hX.cadlag_ae] with ω hω
    have hb (T : ℝ≥0) : BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ T ∧ z = Y ω s} := by
      obtain ⟨b, hb⟩ := restartOccupationBoundBelow (fun s => X s ω) hω (r ω + T)
      refine ⟨b - X (r ω) ω, ?_⟩
      rintro z ⟨s, hs, rfl⟩
      exact sub_le_sub_right (hb ⟨r ω + s, add_le_add le_rfl hs, rfl⟩) _
    have hc (t : ℝ≥0) : ContinuousWithinAt (Y ω) (Ici t) t :=
      ((hω (r ω+t)).1.comp (continuous_const.add continuous_id).continuousWithinAt
        (fun s hs => add_le_add le_rfl (show t ≤ s from hs))).sub continuousWithinAt_const
    exact congrArg (fun y : ℝ => H ω * y) (hSpec (Y ω) hc hb)
  have hQ : (fun ω => R (fun t => X t ω)) =ᵐ[P] Q := by
    filter_upwards [hX.cadlag_ae] with ω hω
    exact hSpec (fun t => X t ω) (fun t => (hω t).1)
      (restartOccupationBoundBelow (fun t => X t ω) hω)
  have hQi : Integrable Q P := by
    refine Integrable.congr ?_ hQ
    apply (integrable_const (1 : ℝ)).mono'
      (hRm.comp (measurable_pi_lambda _ hXm)).aestronglyMeasurable
    exact Eventually.of_forall (fun ω => by
      obtain ⟨h0, h1⟩ := hRb (fun t => X t ω)
      change |R (fun t => X t ω)| ≤ 1
      rw [abs_of_nonneg h0]
      exact h1)
  change Integrable (fun ω => H ω * L ω) P ∧ Integrable Q P ∧ _
  refine ⟨hh.1.congr hL, hQi, ?_⟩
  rw [← integral_congr_ae hL, ← integral_congr_ae hQ]
  exact hh.2
