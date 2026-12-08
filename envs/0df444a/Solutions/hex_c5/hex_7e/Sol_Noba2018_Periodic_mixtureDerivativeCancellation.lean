-- Prove2me | solution 1 for Noba2018.Periodic.mixtureDerivativeCancellation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:26:50.678638+00:00
-- url     : https://prove2.me/submissions/5a9ca0a0-05b8-4763-a28f-ccd19b489c58

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
import Theorems.hex_17.hex_8e.Thm_Noba2018_Periodic_laplaceMixtureDerivative

open MeasureTheory Set Noba2018.Periodic
noncomputable section
set_option autoImplicit false

/-- The exponentially growing terms in the derivative of the positive-rate
profile cancel exactly. This is the remaining signed mixture, including
an integrability conclusion at and above the barrier. -/
theorem solution (μ : Measure ℝ) [IsFiniteMeasure μ] (J : ℝ → ℝ)
    (A θ r C W₀ I b x : ℝ) (hx : 0 < x) (hbx : b ≤ x) (hθ : θ ≠ 0) (hC : C ≠ 0)
    (hInv : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) μ)
    (hJ : IntegrableOn (fun t => Real.exp (-t*x)*J t) (Ioi 0) μ)
    (hcoef : θ-r*W₀-r*I = Real.exp (-θ*b)*C/θ) :
    let M₀ := ∫ t in Ioi (0 : ℝ), Real.exp (-x*t) ∂μ
    let M₁ := ∫ t in Ioi (0 : ℝ), t*Real.exp (-x*t) ∂μ
    let M₂ := ∫ t in Ioi (0 : ℝ), Real.exp (-t*x)*J t ∂μ
    let Mᵧ := ∫ t in Ioi (0 : ℝ), Real.exp (-(x-b)*t)*t⁻¹ ∂μ
    let Mᵢ := ∫ t in Ioi (0 : ℝ), t⁻¹ ∂μ
    let G (t : ℝ) := t+r*W₀+r*J t-Real.exp (t*b)*C/t
    let E := A*Real.exp (θ*x)
    IntegrableOn (fun t => Real.exp (-t*x)*G t) (Ioi 0) μ ∧
    r*(E*θ+M₁-r*W₀*(E-M₀)-r*(E*I-M₂))/C -
      r*(A*(Real.exp (θ*(x-b))-1)/θ-Mᵢ+Mᵧ) =
      r*(A/θ+Mᵢ)+r*(∫ t in Ioi (0 : ℝ), Real.exp (-t*x)*G t ∂μ)/C := by
  dsimp only
  let ν := μ.restrict (Ioi (0 : ℝ))
  have hν : ∀ᵐ t ∂ν, 0 < t := ae_restrict_mem measurableSet_Ioi
  let f₀ := fun t : ℝ => Real.exp (-x*t)
  let f₁ := fun t : ℝ => t*Real.exp (-x*t)
  let f₂ := fun t : ℝ => Real.exp (-t*x)*J t
  let fᵧ := fun t : ℝ => Real.exp (-(x-b)*t)*t⁻¹
  let S := fun t => Real.exp (-t*x)*(t+r*W₀+r*J t-Real.exp (t*b)*C/t)
  have h₀ : Integrable f₀ ν := by simpa [f₀,ν,IntegrableOn] using (laplaceMixtureDerivative μ 0 x hx).2
  have h₁ : Integrable f₁ ν := by simpa [f₁,ν,IntegrableOn] using (laplaceMixtureDerivative μ 1 x hx).2
  have h₂ : Integrable f₂ ν := hJ
  have hᵧ : Integrable fᵧ ν := by
    refine hInv.mono' (by unfold fᵧ; fun_prop) ?_
    filter_upwards [hν] with t ht
    change ‖Real.exp (-(x-b)*t)*t⁻¹‖ ≤ t⁻¹
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr ht.le))]
    exact mul_le_of_le_one_left (inv_nonneg.mpr ht.le)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht.le))
  have hS (t : ℝ) : S t = f₁ t+(r*W₀)*f₀ t+r*f₂ t-C*fᵧ t := by
    have hex : Real.exp (-t*x)*Real.exp (t*b) = Real.exp (-(x-b)*t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hes : Real.exp (-t*x)=Real.exp (-x*t) := by congr 1; ring
    unfold S f₀ f₁ f₂ fᵧ
    calc
      _ = Real.exp (-t*x)*(t+r*W₀+r*J t) -
        (Real.exp (-t*x)*Real.exp (t*b))*C*t⁻¹ := by rw [div_eq_mul_inv]; ring
      _ = _ := by rw [hex,hes]; ring
  have hS' : S = fun t => f₁ t+(r*W₀)*f₀ t+r*f₂ t-C*fᵧ t := funext hS
  have h01 : Integrable (fun t => f₁ t+(r*W₀)*f₀ t) ν := h₁.add (h₀.const_mul _)
  have h012 : Integrable (fun t => f₁ t+(r*W₀)*f₀ t+r*f₂ t) ν := h01.add (h₂.const_mul _)
  have hI : Integrable S ν := by rw [hS']; exact h012.sub (hᵧ.const_mul _)
  refine ⟨hI,?_⟩
  change _ = _ + r*(∫ t, S t ∂ν)/C
  simp_rw [hS']
  rw [integral_sub h012 (hᵧ.const_mul _),integral_add h01 (h₂.const_mul _),
    integral_add h₁ (h₀.const_mul _)]
  simp only [integral_const_mul]
  have hExp : Real.exp (θ*x)*Real.exp (-θ*b)=Real.exp (θ*(x-b)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hc : A*Real.exp (θ*x)*(θ-r*W₀-r*I)=A*Real.exp (θ*(x-b))*C/θ := by
    rw [hcoef, ← hExp]
    ring
  dsimp [f₁,f₀,f₂,fᵧ,ν]
  field_simp [hC,hθ] at hc ⊢
  linear_combination r*hc

#print axioms solution
