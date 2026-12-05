-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.finite_stop_whole_future_path_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:36:34.473617+00:00
-- url     : https://prove2.me/submissions/cde9bbcf-adc2-4300-ab99-eb60bdfddf4b

import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch03

/-- Whole shifted path law at a finite stopping time, as a direct
projection of the strong Markov law. -/
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsLevyProcess B P) (hNat : IsCompletedNaturalFiltration P B F)
    (hMeas : ∀ t, Measurable (B t))
    (hCont : ∀ w, Continuous (fun t => B t w))
    (τ : Ω → ℝ≥0) (hτ : MeasureTheory.IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) :
    Measurable (fun w t => B (τ w + t) w - B (τ w) w) ∧
    P.map (fun w t => B (τ w + t) w - B (τ w) w) = P.map (fun w t => B t w) := by
  have htm : Measurable τ := by
    apply measurable_of_Iic
    intro t
    have h := (F.le t) _ (hτ t)
    exact h.congr (by ext w; exact WithTop.coe_le_coe)
  have hj := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation B hMeas
    (fun w t => (hCont w).continuousWithinAt)
  have hFuture : Measurable (fun w t => B (τ w + t) w - B (τ w) w) := by
    apply measurable_pi_lambda
    intro t
    exact (hj.comp ((htm.add_const t).prodMk measurable_id)).sub (hj.comp (htm.prodMk measurable_id))
  refine ⟨hFuture, ?_⟩
  have hFin : {w : Ω | ((τ w : WithTop ℝ≥0) != ⊤) = true} = univ := by
    ext w
    exact iff_true_intro (bne_iff_ne.mpr WithTop.coe_ne_top)
  have hb := strongMarkovAtExtendedStoppingTime P F B hB hNat
    (fun w => (τ w : WithTop ℝ≥0)) hτ τ (fun _ _ => rfl) univ
    (fun s => (show MeasurableSet[F s] (univ : Set Ω) from MeasurableSet.univ).inter (hτ s))
  simp only [hFin, Measure.restrict_univ, Set.indicator_univ] at hb
  have hMap := congrArg (Measure.map (Prod.snd : ℝ × (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ))) hb
  rw [Measure.map_map measurable_snd (measurable_const.prodMk hFuture), Measure.map_snd_prod,
    Measure.map_apply measurable_const MeasurableSet.univ] at hMap
  simpa [Function.comp_def] using hMap
