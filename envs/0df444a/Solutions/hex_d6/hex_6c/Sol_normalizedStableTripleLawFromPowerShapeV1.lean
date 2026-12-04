-- Prove2me | solution 1 for normalizedStableTripleLawFromPowerShapeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:28:42.123242+00:00
-- url     : https://prove2.me/submissions/deb6b504-460e-47b7-9e3d-b494fb5aa125

import Theorems.hex_c4.hex_f4.Thm_stableTripleRawDensityMassAtOneV1
import Theorems.hex_45.hex_81.Thm_betaPrimePowerKernelLIntegralV1
import Theorems.hex_05.hex_81.Thm_stableTripleOuterBetaReflectionV1
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ → Set ℝ → Set ℝ → Set ℝ → Set Ω)
    (a b C : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hC : 0 < C)
    (h1 : P (B 1 univ univ univ) = 1)
    (hShape : ∀ x : ℝ, 0 < x → ∀ (Au Av Ay : Set ℝ),
      MeasurableSet Au → MeasurableSet Av → MeasurableSet Ay →
      P (B x Au Av Ay) = ENNReal.ofReal C *
        (∫⁻ y : ℝ in Ay ∩ Icc 0 x,
          (∫⁻ v : ℝ in Av ∩ Ici y,
            (∫⁻ u : ℝ in Au ∩ Ioi 0,
              ENNReal.ofReal ((x-y)^(a-1)*(v-y)^(b-1)/((v+u)^(1+(a+b)))) ∂volume) ∂volume) ∂volume)) :
    C = (Real.sin (Real.pi*a)/Real.pi)*(Real.Gamma (a+b+1)/(Real.Gamma a*Real.Gamma b)) ∧
    ∀ x : ℝ, 0 < x → ∀ (Au Av Ay : Set ℝ),
      MeasurableSet Au → MeasurableSet Av → MeasurableSet Ay →
      P (B x Au Av Ay) =
        ENNReal.ofReal ((Real.sin (Real.pi*a)/Real.pi)*(Real.Gamma (a+b+1)/(Real.Gamma a*Real.Gamma b))) *
        (∫⁻ y : ℝ in Ay ∩ Icc 0 x,
          (∫⁻ v : ℝ in Av ∩ Ici y,
            (∫⁻ u : ℝ in Au ∩ Ioi 0,
              ENNReal.ofReal ((x-y)^(a-1)*(v-y)^(b-1)/((v+u)^(1+(a+b)))) ∂volume) ∂volume) ∂volume) := by
  have hMass := hShape 1 one_pos univ univ univ MeasurableSet.univ MeasurableSet.univ MeasurableSet.univ
  simp only [h1,univ_inter] at hMass
  rw [stableTripleRawDensityMassAtOneV1 a b ha ha1 hb (fun y hy => betaPrimePowerKernelLIntegralV1 a b y ha hb hy)
    (stableTripleOuterBetaReflectionV1 a ha ha1)] at hMass
  have hSin := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ha)
    (by simpa using mul_lt_mul_of_pos_left ha1 Real.pi_pos)
  have hA := Real.Gamma_pos_of_pos ha
  have hB := Real.Gamma_pos_of_pos hb
  have hAB := Real.Gamma_pos_of_pos (by linarith : 0 < a+b+1)
  let R := (Real.pi / Real.sin (Real.pi*a)) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a+b+1))
  let S := (Real.sin (Real.pi*a)/Real.pi)*(Real.Gamma (a+b+1)/(Real.Gamma a*Real.Gamma b))
  have hR : 0 ≤ R := by dsimp [R]; positivity
  change 1 = ENNReal.ofReal C * ENNReal.ofReal R at hMass
  have hhR := congrArg ENNReal.toReal hMass
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC.le,ENNReal.toReal_ofReal hR,
    ENNReal.toReal_one] at hhR
  have hRS : R*S = 1 := by
    dsimp [R,S]
    field_simp [Real.pi_ne_zero,hSin.ne',hA.ne',hB.ne',hAB.ne'] <;> ring
  have hCS : C = S := by
    calc
      C = C*(R*S) := by rw [hRS,mul_one]
      _ = S := by rw [← mul_assoc,← hhR,one_mul]
  refine ⟨hCS,?_⟩
  intro x hx Au Av Ay hu hv hy
  simpa only [hCS] using hShape x hx Au Av Ay hu hv hy
