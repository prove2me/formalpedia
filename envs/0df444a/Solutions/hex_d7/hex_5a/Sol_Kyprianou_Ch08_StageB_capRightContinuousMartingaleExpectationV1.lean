-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.capRightContinuousMartingaleExpectationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:37:23.414714+00:00
-- url     : https://prove2.me/submissions/9271845d-8820-45ca-872f-0bad87c785eb

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_84.hex_e1.Thm_Kyprianou_Ch03_boundedStoppingDensityEventV1
import Mathlib.Probability.Martingale.Basic

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08
open scoped NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m)
    (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (H : ℝ → ℝ) (q a y : ℝ)
    (hτ : MeasureTheory.IsStoppingTime F τ)
    (hMart : Martingale (fun (t : ℝ≥0) w => Real.exp (-q * (t : ℝ)) * H (Y t w)) F P)
    (hRight : ∀ᵐ w ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun s : ℝ≥0 => Real.exp (-q * (s : ℝ)) * H (Y s w)) (Ici t) t)
    (hInit : ∀ᵐ w ∂P, Y 0 w = y)
    (n : ℕ) :
    let u := fun w => WithTop.recTopCoe (C := fun _ => ℝ≥0) n (fun t => min t n) (τ w)
    let f := fun w => Real.exp (-q * (u w : ℝ)) * H (Y (u w) w)
    Integrable f P ∧ (∫ w, f w ∂P) = H y := by
  intro u f
  let Z : ℝ≥0 → Ω → ℝ := fun t w => Real.exp (-q * (t : ℝ)) * H (Y t w)
  have hcut (w : Ω) : ((u w : ℝ≥0) : WithTop ℝ≥0) = min (τ w) (n : ℝ≥0) := by
    cases ht : τ w with
    | top => simp [u, ht]
    | coe t =>
      dsimp [u]
      rw [ht]
      change ((min t (n : ℝ≥0) : ℝ≥0) : WithTop ℝ≥0) = _
      exact WithTop.coe_min _ _
  have hτu : MeasureTheory.IsStoppingTime F (fun w => (u w : WithTop ℝ≥0)) := by
    have he : (fun w => (u w : WithTop ℝ≥0)) = fun w => min (τ w) (n : ℝ≥0) := funext hcut
    rw [he]
    exact hτ.min (isStoppingTime_const F _)
  have hb (w : Ω) : u w ≤ n := by
    apply WithTop.coe_le_coe.mp
    rw [hcut]
    exact min_le_right _ _
  obtain ⟨hint, heq⟩ := Kyprianou.Ch03.boundedStoppingDensityEventV1 P F Z hMart hRight
    u hτu (n : ℝ≥0) hb univ MeasurableSet.univ
  have hmean : (∫ w, Z (n : ℝ≥0) w ∂P) = ∫ w, Z 0 w ∂P := by
    have h := integral_congr_ae (hMart.condExp_ae_eq (show (0 : ℝ≥0) ≤ n from zero_le))
    rw [integral_condExp (F.le 0)] at h
    exact h
  have h0 : (∫ w, Z 0 w ∂P) = H y := by
    have h : Z 0 =ᵐ[P] fun _ => H y := by
      filter_upwards [hInit] with w hw
      simp [Z, hw]
    rw [integral_congr_ae h, integral_const]
    simp [measureReal_def]
  simp only [indicator_univ] at hint heq
  exact ⟨hint, heq.trans (hmean.trans h0)⟩
