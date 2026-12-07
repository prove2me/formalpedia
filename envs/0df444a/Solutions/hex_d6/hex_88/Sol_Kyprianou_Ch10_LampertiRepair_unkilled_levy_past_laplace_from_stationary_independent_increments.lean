-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.unkilled_levy_past_laplace_from_stationary_independent_increments
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:23:23.986812+00:00
-- url     : https://prove2.me/submissions/afcd7dad-8056-45ec-b5a5-24588e35cd30

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X)
    (x : ℝ) (s d q : Time) (c : ℝ)
    (B : Set ({r : Time // r ≤ s} → ℝ)) (hB : MeasurableSet B)
    (hExp : (∫ w, Real.exp (-((q : ℝ) * X.path d w)) ∂X.law 0) = c) :
    let A := {w : Ω | (fun r : {r : Time // r ≤ s} => X.path r.1 w) ∈ B}
    (∫ w in A, Real.exp (-((q : ℝ) * X.path (s+d) w)) ∂X.law x) =
      c * ∫ w in A, Real.exp (-((q : ℝ) * X.path s w)) ∂X.law x := by
  let I := {r : Time // r ≤ s}
  let P := X.law x
  let F (w : Ω) (r : I) := X.path r.1 w
  let Z (w : Ω) := X.path (s+d) w - X.path s w
  let A := F ⁻¹' B
  let h (z : ℝ) := Real.exp (-((q : ℝ) * z))
  let J (z : I → ℝ) := B.indicator (fun z => h (z ⟨s,le_rfl⟩)) z
  have hF : Measurable F := measurable_pi_lambda _ (fun r => X.coordinate_measurable r.1)
  have hZ : Measurable Z := (X.coordinate_measurable (s+d)).sub (X.coordinate_measurable s)
  have hh : Measurable h := by fun_prop
  have hJ : Measurable J := (hh.comp (measurable_pi_apply _)).indicator hB
  have hA : MeasurableSet A := hF hB
  have hI : IndepFun F Z P := hX.2.2 x s d
  have htest := (hI.comp hJ hh).integral_fun_mul_eq_mul_integral
      (hJ.comp hF).aestronglyMeasurable (hh.comp hZ).aestronglyMeasurable
  have hE (w : Ω) : J (F w) * h (Z w) = A.indicator (fun w => h (X.path (s+d) w)) w := by
    by_cases hw : w ∈ A
    · have hB' : F w ∈ B := hw
      simp only [J,indicator_of_mem hB',indicator_of_mem hw,h,F,Z,← Real.exp_add]
      congr 1
      ring
    · have hB' : F w ∉ B := hw
      simp [J,hw,hB']
  have hJ' (w : Ω) : J (F w) = A.indicator (fun w => h (X.path s w)) w := by
    by_cases hw : w ∈ A
    · simp [J,hw,show F w ∈ B from hw,F]
    · simp [J,hw,show F w ∉ B from hw]
  change (∫ w in A, h (X.path (s+d) w) ∂P) = c * ∫ w in A, h (X.path s w) ∂P
  simp_rw [Function.comp_apply,hE,hJ',integral_indicator hA] at htest
  have hM : (∫ w, h (Z w) ∂P) = c := by
    rw [← integral_map hZ.aemeasurable hh.aestronglyMeasurable,hX.2.1 x s d,
      integral_map (X.coordinate_measurable d).aemeasurable hh.aestronglyMeasurable]
    exact hExp
  rw [hM,mul_comm] at htest
  exact htest
