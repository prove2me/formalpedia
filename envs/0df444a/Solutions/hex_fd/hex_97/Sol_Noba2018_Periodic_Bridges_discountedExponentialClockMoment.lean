-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.discountedExponentialClockMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:33:57.722783+00:00
-- url     : https://prove2.me/submissions/037acec7-403b-4dec-a5ed-4e8812c2ddbb

import Theorems.hex_ec.hex_7b.Thm_Noba2018_Periodic_Bridges_discounted_independent_arrival_density
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r s : ℝ) (hr : 0 < r) (hs : 0 ≤ s) (hdom : L.ψ s < q+r) :
    (∫⁻ w : Ω × ℝ, ENNReal.ofReal (Real.exp (-q*w.2)) *
      ENNReal.ofReal (Real.exp (s*L.X w.2.toNNReal w.1)) ∂(P.prod (expMeasure r))) =
      ENNReal.ofReal (r/(q+r-L.ψ s)) := by
  letI : IsProbabilityMeasure P := L.isProbability
  let F (z : ℝ≥0 × Ω) := ENNReal.ofReal (Real.exp (s*L.X z.1 z.2))
  have hX (t : ℝ≥0) : Measurable (L.X t) := (L.adapted t).mono (𝓕.le t) le_rfl
  have hXj := rightContinuous_measurable_sections_joint_evaluation L.X hX L.rightCont
  have hF : Measurable F := ((measurable_const.mul hXj).exp).ennreal_ofReal
  let a := q+r-L.ψ s
  have ha : 0 < a := sub_pos.mpr hdom
  change (∫⁻ w : Ω × ℝ, ENNReal.ofReal (Real.exp (-q*w.2))*F (w.2.toNNReal,w.1)
    ∂(P.prod (expMeasure r))) = _
  rw [Noba2018.Periodic.Bridges.discounted_independent_arrival_density P F hF q r hr]
  have hStep (t : ℝ≥0) :
      ENNReal.ofReal (Real.exp (-(q+r)*(t:ℝ)))*(∫⁻ w, F (t,w) ∂P) =
        ENNReal.ofReal (Real.exp (-a*(t:ℝ))) := by
    have H := L.laplace t s hs
    have hPos : 0 ≤ᵐ[P] fun w => Real.exp (s*L.X t w) :=
      Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _)
    change ENNReal.ofReal (Real.exp (-(q+r)*(t:ℝ)))*
      (∫⁻ w, ENNReal.ofReal (Real.exp (s*L.X t w)) ∂P) = _
    rw [← ofReal_integral_eq_lintegral_ofReal H.1 hPos,H.2,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    change ENNReal.ofReal (Real.exp (-(q+r)*(t:ℝ)+(t:ℝ)*L.ψ s)) = _
    congr 2
    dsimp [a]
    ring
  simp_rw [hStep]
  have hMea : Measurable (fun t : ℝ≥0 => ENNReal.ofReal (Real.exp (-a*(t:ℝ)))) :=
    ((measurable_const.mul measurable_subtype_coe).exp).ennreal_ofReal
  rw [lintegral_map hMea measurable_real_toNNReal]
  have hCon : (∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (Real.exp (-a*(t.toNNReal:ℝ)))) =
      ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (Real.exp (-a*t)) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with t ht
    rw [Real.coe_toNNReal _ ht]
  rw [hCon]
  have hInt : IntegrableOn (fun t : ℝ => Real.exp (-a*t)) (Ici 0) := by
    apply (integrableOn_Ici_iff_integrableOn_Ioi).mpr
    exact integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0
  have hPos : 0 ≤ᵐ[volume.restrict (Ici (0:ℝ))] (fun t : ℝ => Real.exp (-a*t)) :=
    Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hPos, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (neg_neg_of_pos ha), ← ENNReal.ofReal_mul hr.le]
  congr 1
  change r*(-Real.exp (-a*0)/(-a)) = r/a
  simp [div_eq_mul_inv]
