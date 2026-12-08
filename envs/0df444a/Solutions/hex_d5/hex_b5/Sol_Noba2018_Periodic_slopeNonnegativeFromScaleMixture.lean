-- Prove2me | solution 1 for Noba2018.Periodic.slopeNonnegativeFromScaleMixture
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:33:30.979862+00:00
-- url     : https://prove2.me/submissions/b0e7dc56-c978-425e-8b78-8c964dc52525

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic
import Theorems.hex_8f.hex_8e.Thm_Noba2018_Periodic_lowerSlopeFromMixture

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- The nonnegative profile slope above the barrier uses only the signed
mixture's lower envelope, not the one-sign upper-cap or a clock on Ω. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (q r : ℝ)
    (W V : ℝ → ℝ) (μ : Measure ℝ) (b x : ℝ) (hb : 0 ≤ b) (hbx : b ≤ x) (hr : 0 < r)
    (hθ : 0 < phi L (q+r)) (hδ : 0 < deriv L.ψ (phi L (q+r)))
    (hC : 0 < phi L (q+r)*g L q r W b)
    (hw : 0 ≤ W 0) (hW : Monotone W)
    (hInv : IntegrableOn (fun t : ℝ => 1/t) (Ioi 0) μ)
    (hInt : IntegrableOn (fun t => Real.exp (-t*x)*mixtureG L q r W t b) (Ioi 0) μ)
    (hRep : deriv (profile L q r W V b) x = mixtureK L q r μ+
      r*(∫ t in Ioi (0 : ℝ), Real.exp (-t*x)*mixtureG L q r W t b ∂μ)/
        (phi L (q+r)*g L q r W b)) :
    0 ≤ deriv (profile L q r W V b) x := by
  let θ := phi L (q+r)
  let A := (deriv L.ψ θ)⁻¹
  let C := θ*g L q r W b
  let G (t : ℝ) := mixtureG L q r W t b
  have hG (t : ℝ) (ht : 0 < t) : -(Real.exp (t*b)*C/t) ≤ G t := by
    have hJ : 0 ≤ ∫ u in (0 : ℝ)..b,Real.exp (u*t)*deriv W u :=
      intervalIntegral.integral_nonneg_of_forall hb
        (fun _ => mul_nonneg (Real.exp_pos _).le hW.deriv_nonneg)
    change -(Real.exp (t*b)*C/t) ≤
      t+r*W 0+r*(∫ u in (0 : ℝ)..b,Real.exp (u*t)*deriv W u)-Real.exp (t*b)*θ*g L q r W b/t
    dsimp [C]
    have he : Real.exp (t*b)*(θ*g L q r W b) = Real.exp (t*b)*θ*g L q r W b := by ring
    rw [he]
    linarith [mul_nonneg hr.le hw,mul_nonneg hr.le hJ]
  have hA : 0 < A := inv_pos.mpr hδ
  have hK : mixtureK L q r μ = r*(A/θ+∫ t in Ioi (0 : ℝ), 1/t ∂μ) := by
    unfold mixtureK
    have hn : θ ≠ 0 := hθ.ne'
    have hδn : deriv L.ψ θ ≠ 0 := hδ.ne'
    have he : 1/(θ*deriv L.ψ θ) = A/θ := by
      unfold A
      field_simp [hn,hδn]
    rw [he]
  have H := lowerSlopeFromMixture μ G r C A θ b x hr hC hA hθ hbx hG hInv hInt
  rw [← hK] at H
  exact (div_nonneg (mul_nonneg hr.le hA.le) hθ.le).trans (H.trans_eq hRep.symm)

#print axioms solution
