-- Prove2me | solution 1 for AccelScal.UCMonopoly.lemma_1_uc
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T17:03:53.922671+00:00
-- url     : https://prove2.me/submissions/092b9f2f-abea-425d-9d1d-66e10b9cc240

import Mathlib
import Definitions.hex_76.hex_a8.Def_AccelScal_UCMonopoly_Setting
set_option autoImplicit false
namespace AccelScal.UCMonopoly
open MeasureTheory Set

lemma exp_int (l r : ℝ) (hl : 0 < l) (hr : 0 < r) (a c : ℝ) :
    ∫ τ, (a * Real.exp (-r * τ) + c) ∂(ProbabilityTheory.expMeasure l) = a * (l / (l + r)) + c := by
  unfold ProbabilityTheory.expMeasure ProbabilityTheory.gammaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul]
  · have h1 : ∀ x : ℝ, (ProbabilityTheory.gammaPDF 1 l x).toReal * (a * Real.exp (-r * x) + c)
        = (Ici (0:ℝ)).indicator (fun x => l * Real.exp (-(l * x)) * (a * Real.exp (-r * x) + c)) x := by
      intro x
      have := ProbabilityTheory.exponentialPDF_eq l x
      change (ProbabilityTheory.exponentialPDF l x).toReal * _ = _
      rw [this]
      by_cases hx : 0 ≤ x
      · simp only [if_pos hx, indicator_of_mem (show x ∈ Ici (0:ℝ) from hx)]
        rw [ENNReal.toReal_ofReal (by positivity)]
      · simp [hx]
    simp_rw [smul_eq_mul, h1]
    rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    have e1 : ∀ x : ℝ, l * Real.exp (-(l * x)) * (a * Real.exp (-r * x) + c)
        = (l * a) * Real.exp (-(l + r) * x) + (l * c) * Real.exp (-l * x) := by
      intro x
      have : Real.exp (-(l + r) * x) = Real.exp (-(l * x)) * Real.exp (-r * x) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]; rw [show -l * x = -(l * x) by ring]; ring
    simp_rw [e1]
    have i1 : ∀ s : ℝ, 0 < s → IntegrableOn (fun x : ℝ => Real.exp (-s * x)) (Ioi 0) := by
      intro s hs
      have := integrableOn_exp_mul_Ioi (a := -s) (by linarith) (0:ℝ)
      exact this
    rw [integral_add, integral_const_mul, integral_const_mul, integral_exp_mul_Ioi (by linarith),
      integral_exp_mul_Ioi (by linarith)]
    · simp only [mul_zero, Real.exp_zero]
      field_simp
    · exact ((i1 _ (by linarith)).const_mul _)
    · exact ((i1 _ hl).const_mul _)
  · exact (ProbabilityTheory.measurable_gammaPDFReal 1 l).ennreal_ofReal
  · exact Filter.Eventually.of_forall (fun x => by
      unfold ProbabilityTheory.gammaPDF; exact ENNReal.ofReal_lt_top)

lemma inner (r τ : ℝ) (hr : 0 < r) :
    ∫ t in (0:ℝ)..τ, Real.exp (-r * t) = (1 - Real.exp (-r * τ)) / r := by
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.exp t) (c := -r) (by linarith)]
  rw [integral_exp]
  simp only [mul_zero, Real.exp_zero]
  have := hr.ne'
  rw [show -r * τ = -(r * τ) by ring]
  have h : r * r⁻¹ = 1 := mul_inv_cancel₀ this
  rw [eq_div_iff this]
  ring_nf
  linear_combination (1 - Real.exp (-(r * τ))) * h

theorem main (T : Tech) (hT : T.Standing) (r : ℝ) (hr : 0 < r) (R : ℝ) (hR : 0 < R) :
    ucPayoff T r R = (T.u R * T.lam R - R) / (T.lam R + r) := by
  obtain ⟨hA, hη, -, -, -, -, -, -⟩ := hT
  have hl : 0 < T.lam R := by unfold Tech.lam; positivity
  unfold ucPayoff
  have : ∀ τ : ℝ, Real.exp (-r * τ) * T.u R - R * ∫ t in (0 : ℝ)..τ, Real.exp (-r * t)
      = (T.u R + R / r) * Real.exp (-r * τ) + (-(R / r)) := by
    intro τ
    rw [inner r τ hr]; field_simp; ring
  simp_rw [this]
  rw [exp_int _ _ hl hr]
  field_simp
  ring

end AccelScal.UCMonopoly

theorem solution (T : AccelScal.UCMonopoly.Tech) (hT : T.Standing) (r : ℝ) (hr : 0 < r) (R : ℝ) (hR : 0 < R) :
    AccelScal.UCMonopoly.ucPayoff T r R = (T.u R * T.lam R - R) / (T.lam R + r) :=
  AccelScal.UCMonopoly.main T hT r hr R hR
