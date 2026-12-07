-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.restricted_progeny_discount_real_integral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:49:33.14304+00:00
-- url     : https://prove2.me/submissions/7ab35e88-cee2-4a50-8c39-cda114bf0355

import Theorems.hex_13.hex_de.Thm_Kyprianou_Ch10_ProgenyClock_extended_progeny_discount_matches_chapter_eight
import Theorems.hex_a3.hex_32.Thm_Kyprianou_Ch10_ProgenyClock_extended_progeny_discount_measurable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageD (upcross extinction IsScaleFunction MechanismGrows scaleZ extendedProgenyLaplace)
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3)
theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (q : Time) (τ : Ω → Mass) (E : Set Ω)
    (hτ : Measurable τ) (hE : MeasurableSet E) :
    (∫⁻ w in E, extendedProgenyLaplace q (τ w) ∂P).toReal =
      ∫ w, E.indicator (fun v => discountedAt (q : ℝ) (show WithTop Time from τ v)) w ∂P := by
  classical
  let f := E.indicator (fun w => discountedAt (q : ℝ) (show WithTop Time from τ w))
  have hn : ∀ w, 0 ≤ f w := by
    intro w
    unfold f Set.indicator
    split
    · suffices ∀ t : WithTop Time, 0 ≤ discountedAt (q : ℝ) t from this (τ w)
      intro t
      induction t using WithTop.recTopCoe with
      | top => exact le_rfl
      | coe => exact Real.exp_nonneg _
    · exact le_rfl
  have hEq : (fun w => ENNReal.ofReal (f w)) = E.indicator (fun w => extendedProgenyLaplace q (τ w)) := by
    funext w
    by_cases hw : w ∈ E
    · rw [indicator_of_mem hw]
      change ENNReal.ofReal (E.indicator (fun v => discountedAt (q : ℝ) (show WithTop Time from τ v)) w) = _
      rw [indicator_of_mem hw]
      exact (Kyprianou.Ch10.ProgenyClock.extended_progeny_discount_matches_chapter_eight q (show WithTop Time from τ w)).symm
    · simp [f,hw,indicator_of_notMem]
  have hFM : Measurable (fun w => ENNReal.ofReal (f w)) := by
    rw [hEq]
    exact ((Kyprianou.Ch10.ProgenyClock.extended_progeny_discount_measurable q).comp hτ).indicator hE
  have hF : Measurable f := by
    have H : (fun w => (ENNReal.ofReal (f w)).toReal) = f := by
      funext w
      exact ENNReal.toReal_ofReal (hn w)
    rw [← H]
    exact ENNReal.measurable_toReal.comp hFM
  change _ = ∫ w, f w ∂P
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hn) hF.aestronglyMeasurable,
    hEq,lintegral_indicator hE]

