-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.causalGeneratorLaplaceFibre
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:31:36.812994+00:00
-- url     : https://prove2.me/submissions/18b68b48-0efb-48bf-9e2f-4d6829bfe892

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_ac.hex_62.Thm_Noba2018_Periodic_Bridges_causalLaplaceNegativeShift
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
open MeasureTheory Set AvramDividend.Classical
noncomputable section
set_option autoImplicit false

theorem solution (U : ℝ → ℝ) (hU0 : ∀ x < 0, U x = 0)
    (hUnn : ∀ x, 0 ≤ U x) (hUm : Monotone U)
    (θ : ℝ) (hU : IntegrableOn (fun x => Real.exp (-(θ*x))*U x) (Ioi 0))
    (hD : IntegrableOn (fun x => Real.exp (-(θ*x))*deriv U x) (Ioi 0))
    (hDE : (∫ x in Ioi (0 : ℝ), Real.exp (-(θ*x))*deriv U x) =
      θ*(∫ x in Ioi (0 : ℝ), Real.exp (-(θ*x))*U x))
    (y : ℝ) (hy : y ≤ 0) :
    let K (x : ℝ) := Real.exp (-(θ*x))*SpectrallyNegativeLevy.generatorIntegrand U x y
    IntegrableOn K (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), K x) =
      (∫ x in Ioi (0 : ℝ), Real.exp (-(θ*x))*U x)*
        (Real.exp (θ*y)-1-θ*y*(Ioo (-1 : ℝ) 1).indicator (fun _ => 1) y) := by
  let E (x : ℝ) := Real.exp (-(θ*x))
  let C := y*(Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) y
  let K (x : ℝ) := E x*SpectrallyNegativeLevy.generatorIntegrand U x y
  have he (x : ℝ) : K x = E x*U (x+y)-E x*U x-C*(E x*deriv U x) := by
    dsimp [K,C,SpectrallyNegativeLevy.generatorIntegrand]
    ring
  obtain ⟨hS,hSE⟩ := Noba2018.Periodic.Bridges.causalLaplaceNegativeShift U hU0 hUnn hUm θ hU y hy
  have hCI : IntegrableOn (fun x => C*(E x*deriv U x)) (Ioi 0) := hD.const_mul C
  have he' := funext he
  change IntegrableOn K (Ioi 0) ∧ (∫ x in Ioi (0 : ℝ), K x) = _
  rw [he']
  refine ⟨(hS.sub hU).sub hCI,?_⟩
  have e₁ : (∫ x in Ioi (0 : ℝ), E x*U (x+y)-E x*U x) =
      (∫ x in Ioi (0 : ℝ), E x*U (x+y))-(∫ x in Ioi (0 : ℝ), E x*U x) := by
    simpa only [Pi.sub_apply] using integral_sub hS hU
  have e₂ : (∫ x in Ioi (0 : ℝ), E x*U (x+y)-E x*U x-C*(E x*deriv U x)) =
      (∫ x in Ioi (0 : ℝ), E x*U (x+y)-E x*U x)-(∫ x in Ioi (0 : ℝ), C*(E x*deriv U x)) := by
    simpa only [Pi.sub_apply] using integral_sub (hS.sub hU) hCI
  rw [e₂,e₁,integral_const_mul,hSE,hDE]
  dsimp [C,E]
  have E1 : (1 : ℝ → ℝ) = fun _ => (1:ℝ) := rfl
  rw [E1]
  ring
