-- Prove2me | solution 1 for DriftVarCtrl.FixedLB.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:57:12.147023+00:00
-- url     : https://prove2.me/submissions/2e753fbc-29f3-4e6c-8c03-c693542e4a58

import Mathlib
import Definitions.hex_b7.hex_35.Def_DriftVarCtrl_FixedLB_Model
import Definitions.hex_e2.hex_1d.Def_DriftVarCtrl_FixedLB_Constants
import Definitions.hex_2c.hex_6f.Def_DriftVarCtrl_FixedLB_TwoInterval

/-!
# Lemma 5: `f₁` vanishes at the two degenerate switching points

`V_SU` is an affine function plus a multiple of `e^{-v₂ x}`, so `f₁` has the closed form

`f₁(S, h) = h₁ - μ₁ h / μ₂ + (σ₁² / 2) (v₂ - v₁) · A₃(S, h) v₂ e^{-v₂ S}`.

Along the line `h = d Δh₁ + h*₂` (with `d` a free real number) this gives

* `f₁(0, d Δh₁ + h*₂) = Δh₁ (1 - d D)`, where `D` is the denominator of `dᴸ₂`, and
* `f₁(U, d Δh₁ + h*₂) = (σ₁² / σ₂²) Δh₁ (dᵁ₁ - d)`.

The first vanishes at `d = dᴸ₂ = 1 / D` (here `v₁ < v₂` is used, to know `D ≠ 0`), the second at
`d = dᵁ₁`.
-/

open DriftVarCtrl.FixedLB

namespace DriftVarCtrlLemma5

/-! ### Two derivative computations -/

/-- The derivative of `y ↦ a * y + b + c * (exp (k * y) - d)` at `x` is
`a + c * (k * exp (k * x))`. -/
theorem hasDerivAt_affine_add_exp (a b c k d x : ℝ) :
    HasDerivAt (fun y : ℝ => a * y + b + c * (Real.exp (k * y) - d))
      (a + c * (k * Real.exp (k * x))) x := by
  have h1 : HasDerivAt (fun y : ℝ => k * y) k x := hasDerivAt_const_mul k
  have h2 : HasDerivAt (fun y : ℝ => Real.exp (k * y)) (Real.exp (k * x) * k) x := h1.exp
  have h3 : HasDerivAt (fun y : ℝ => a * y) a x := hasDerivAt_const_mul a
  have h4 : HasDerivAt (fun y : ℝ => a * y + b + c * (Real.exp (k * y) - d))
      (a + c * (Real.exp (k * x) * k)) x :=
    (h3.add_const b).add ((h2.sub_const d).const_mul c)
  exact h4.congr_deriv (by ring)

/-- The derivative of `y ↦ a + c * (k * exp (k * y))` at `x` is
`c * (k * (k * exp (k * x)))`. -/
theorem hasDerivAt_const_add_exp (a c k x : ℝ) :
    HasDerivAt (fun y : ℝ => a + c * (k * Real.exp (k * y)))
      (c * (k * (k * Real.exp (k * x)))) x := by
  have h1 : HasDerivAt (fun y : ℝ => k * y) k x := hasDerivAt_const_mul k
  have h2 : HasDerivAt (fun y : ℝ => Real.exp (k * y)) (Real.exp (k * x) * k) x := h1.exp
  have h4 : HasDerivAt (fun y : ℝ => a + c * (k * Real.exp (k * y)))
      (c * (k * (Real.exp (k * x) * k))) x :=
    ((h2.const_mul k).const_mul c).const_add a
  exact h4.congr_deriv (by ring)

/-! ### Positivity of the effective drifts -/

theorem v_one_pos (p : Params) : 0 < v p .one :=
  div_pos (mul_pos two_pos p.hμ₁) (pow_pos p.hσ₁ 2)

theorem v_two_pos (p : Params) : 0 < v p .two :=
  div_pos (mul_pos two_pos p.hμ₂) (pow_pos p.hσ₂ 2)

/-- `e^{-v₂ U} < 1`, i.e. `1 - e^{-v₂ U} > 0`. -/
theorem one_sub_exp_pos (p : Params) : 0 < 1 - Real.exp (-v p .two * p.U) := by
  rw [sub_pos, Real.exp_lt_one_iff, neg_mul, neg_lt_zero]
  exact mul_pos (v_two_pos p) p.hU

/-- `e^{v₁ U} > 1`, i.e. `e^{v₁ U} - 1 > 0`. -/
theorem exp_sub_one_pos (p : Params) : 0 < Real.exp (v p .one * p.U) - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (v_one_pos p) p.hU))

/-! ### Closed form of `f₁` -/

/-- Closed form of `f₁`:
`f₁(S, h) = h₁ - μ₁ h / μ₂ + (σ₁² / 2) (v₂ - v₁) · A₃(S, h) v₂ e^{-v₂ S}`. -/
theorem f1_eq (p : Params) (S h : ℝ) :
    f1 p S h = p.h₁ - p.μ₁ * (h / p.μ₂)
      + p.σ₁ ^ 2 / 2 * (v p .two - v p .one)
        * (A3 p S h * (v p .two * Real.exp (-v p .two * S))) := by
  -- `V_SU'(x) = -h/μ₂ - A₃ v₂ e^{-v₂ x}`
  have h1 : ∀ x : ℝ, deriv (VSU p S h) x
      = -(h / p.μ₂) + A3 p S h * (-v p .two * Real.exp (-v p .two * x)) := fun x =>
    (hasDerivAt_affine_add_exp (-(h / p.μ₂)) ((p.M * p.μ₂ + h * p.U) / p.μ₂) (A3 p S h)
      (-v p .two) (Real.exp (-v p .two * p.U)) x).deriv
  have h1' : deriv (VSU p S h)
      = fun x : ℝ => -(h / p.μ₂) + A3 p S h * (-v p .two * Real.exp (-v p .two * x)) :=
    funext h1
  -- `V_SU''(S) = A₃ v₂² e^{-v₂ S}`
  have h2 : deriv (deriv (VSU p S h)) S
      = A3 p S h * (-v p .two * (-v p .two * Real.exp (-v p .two * S))) := by
    rw [h1']
    exact (hasDerivAt_const_add_exp (-(h / p.μ₂)) (A3 p S h) (-v p .two) S).deriv
  -- `μ₁ = (σ₁² / 2) v₁`
  have hμ : p.σ₁ ^ 2 / 2 * v p .one = p.μ₁ := by
    have hσ : p.σ₁ ≠ 0 := p.hσ₁.ne'
    change p.σ₁ ^ 2 / 2 * (2 * p.μ₁ / p.σ₁ ^ 2) = p.μ₁
    field_simp
  unfold f1 F1
  rw [h1 S, h2]
  linear_combination (A3 p S h * v p .two * Real.exp (-v p .two * S)) * hμ

/-! ### The left endpoint `S = 0` -/

/-- `A₃(0, h) = -(M μ₂ + h U) / (μ₂ (1 - e^{-v₂ U}))`. -/
theorem A3_zero (p : Params) (h : ℝ) :
    A3 p 0 h = -((p.M * p.μ₂ + h * p.U) / p.μ₂) / (1 - Real.exp (-v p .two * p.U)) := by
  unfold A3
  simp only [mul_zero, Real.exp_zero, sub_self, zero_div, zero_mul, zero_sub, mul_one, zero_add]

/-- Along the line `h = d Δh₁ + h*₂`, the function `f₁(0, ·)` equals
`Δh₁ (1 - d (μ₁/μ₂ + (σ₁²/σ₂²) (v₂ - v₁) U / (1 - e^{-v₂ U})))`. -/
theorem f1_zero_eq (p : Params) (d : ℝ) :
    f1 p 0 (d * Δh p .one + hstar p .two)
      = Δh p .one * (1 - d * (p.μ₁ / p.μ₂ + p.σ₁ ^ 2 / p.σ₂ ^ 2 * (v p .two - v p .one)
          * (p.U / (1 - Real.exp (-v p .two * p.U))))) := by
  have hμ₂ : p.μ₂ ≠ 0 := p.hμ₂.ne'
  have hσ₂ : p.σ₂ ≠ 0 := p.hσ₂.ne'
  have hU : p.U ≠ 0 := p.hU.ne'
  have hE : 1 - Real.exp (-v p .two * p.U) ≠ 0 := (one_sub_exp_pos p).ne'
  have hΔ : Δh p .one = p.h₁ - -p.M * p.μ₁ / p.U := rfl
  have hstar₂ : hstar p .two = -p.M * p.μ₂ / p.U := rfl
  have hv₂ : v p .two = 2 * p.μ₂ / p.σ₂ ^ 2 := rfl
  -- insert the closed form of `f₁` and the value of `A₃(0, h)`; note `e^{-v₂ · 0} = 1`
  rw [f1_eq, A3_zero, mul_zero, Real.exp_zero, mul_one, hΔ, hstar₂]
  -- what is left is an identity of rational functions in `μ₁, μ₂, σ₁, σ₂, h₁, U, M, d`,
  -- in `w = v₂ - v₁` and in `e = 1 - e^{-v₂ U}`
  generalize v p .two - v p .one = w
  generalize 1 - Real.exp (-v p .two * p.U) = e at hE ⊢
  rw [hv₂]
  field_simp
  ring

/-- If `v₁ < v₂`, the denominator of `dᴸ₂` is positive, so `dᴸ₂` times it is `1`. -/
theorem dL2_mul_eq_one (p : Params) (hv : v p .one < v p .two) :
    dL2 p * (p.μ₁ / p.μ₂ + p.σ₁ ^ 2 / p.σ₂ ^ 2 * (v p .two - v p .one)
      * (p.U / (1 - Real.exp (-v p .two * p.U)))) = 1 := by
  have hD : 0 < p.μ₁ / p.μ₂ + p.σ₁ ^ 2 / p.σ₂ ^ 2 * (v p .two - v p .one)
      * (p.U / (1 - Real.exp (-v p .two * p.U))) :=
    add_pos (div_pos p.hμ₁ p.hμ₂)
      (mul_pos (mul_pos (div_pos (pow_pos p.hσ₁ 2) (pow_pos p.hσ₂ 2)) (sub_pos.mpr hv))
        (div_pos p.hU (one_sub_exp_pos p)))
  exact one_div_mul_cancel hD.ne'

/-! ### The right endpoint `S = U` -/

/-- `A₃(U, h) v₂ e^{-v₂ U} = (h₁/μ₁ - h/μ₂) - v₁ (M μ₁ + h₁ U) / (μ₁ (e^{v₁ U} - 1))`. -/
theorem A3_U (p : Params) (h : ℝ) :
    A3 p p.U h * (v p .two * Real.exp (-v p .two * p.U))
      = (p.h₁ / p.μ₁ - h / p.μ₂)
        - v p .one * (p.M * p.μ₁ + p.h₁ * p.U) / (p.μ₁ * (Real.exp (v p .one * p.U) - 1)) := by
  have hμ₁ : p.μ₁ ≠ 0 := p.hμ₁.ne'
  have hμ₂ : p.μ₂ ≠ 0 := p.hμ₂.ne'
  have hv₁ : v p .one ≠ 0 := (v_one_pos p).ne'
  have hv₂ : v p .two ≠ 0 := (v_two_pos p).ne'
  have hE : Real.exp (-v p .two * p.U) ≠ 0 := (Real.exp_pos _).ne'
  have hX : Real.exp (v p .one * p.U) - 1 ≠ 0 := (exp_sub_one_pos p).ne'
  -- `e^{-(v₂ - v₁) U} = e^{-v₂ U} e^{v₁ U}`
  have hexp : Real.exp (-(v p .two - v p .one) * p.U)
      = Real.exp (-v p .two * p.U) * Real.exp (v p .one * p.U) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold A3
  rw [hexp]
  generalize Real.exp (-v p .two * p.U) = E at hE ⊢
  generalize Real.exp (v p .one * p.U) = X at hX ⊢
  generalize v p .one = v₁ at hv₁ ⊢
  generalize v p .two = v₂ at hv₂ ⊢
  -- the denominator of `A₃(U, h)` is `(v₂ / v₁) e^{-v₂ U} (e^{v₁ U} - 1)`
  have hden : v₂ / v₁ * (E * X) - v₂ / v₁ * E + E - E = v₂ / v₁ * E * (X - 1) := by ring
  rw [hden]
  field_simp
  ring

/-- `dᵁ₁ = μ₂/μ₁ - (σ₂²/σ₁²) (v₂ - v₁) U / (e^{v₁ U} - 1)`. -/
theorem dU1_eq (p : Params) :
    dU1 p = p.μ₂ / p.μ₁ - p.σ₂ ^ 2 / p.σ₁ ^ 2 * (v p .two - v p .one)
      * (p.U / (Real.exp (v p .one * p.U) - 1)) := by
  have hX : Real.exp (v p .one * p.U) - 1 ≠ 0 := (exp_sub_one_pos p).ne'
  have hX0 : Real.exp (v p .one * p.U) ≠ 0 := (Real.exp_pos _).ne'
  -- `e^{-v₁ U} = 1 / e^{v₁ U}`
  have hexp : Real.exp (-v p .one * p.U) = (Real.exp (v p .one * p.U))⁻¹ := by
    rw [← Real.exp_neg, neg_mul]
  unfold dU1
  rw [hexp]
  generalize Real.exp (v p .one * p.U) = X at hX hX0 ⊢
  generalize v p .two - v p .one = w
  field_simp
  ring

/-- Along the line `h = d Δh₁ + h*₂`, the function `f₁(U, ·)` equals
`(σ₁²/σ₂²) Δh₁ (dᵁ₁ - d)`. -/
theorem f1_U_eq (p : Params) (d : ℝ) :
    f1 p p.U (d * Δh p .one + hstar p .two)
      = p.σ₁ ^ 2 / p.σ₂ ^ 2 * Δh p .one * (dU1 p - d) := by
  have hμ₁ : p.μ₁ ≠ 0 := p.hμ₁.ne'
  have hμ₂ : p.μ₂ ≠ 0 := p.hμ₂.ne'
  have hσ₁ : p.σ₁ ≠ 0 := p.hσ₁.ne'
  have hσ₂ : p.σ₂ ≠ 0 := p.hσ₂.ne'
  have hU : p.U ≠ 0 := p.hU.ne'
  have hX : Real.exp (v p .one * p.U) - 1 ≠ 0 := (exp_sub_one_pos p).ne'
  have hΔ : Δh p .one = p.h₁ - -p.M * p.μ₁ / p.U := rfl
  have hstar₂ : hstar p .two = -p.M * p.μ₂ / p.U := rfl
  have hv₁ : v p .one = 2 * p.μ₁ / p.σ₁ ^ 2 := rfl
  have hv₂ : v p .two = 2 * p.μ₂ / p.σ₂ ^ 2 := rfl
  -- insert the closed form of `f₁`, the value of `A₃(U, h) v₂ e^{-v₂ U}` and the form of `dᵁ₁`
  rw [f1_eq, A3_U, dU1_eq, hΔ, hstar₂]
  -- what is left is an identity of rational functions in `μ₁, μ₂, σ₁, σ₂, h₁, U, M, d`
  -- and in `X = e^{v₁ U}`
  generalize Real.exp (v p .one * p.U) = X at hX ⊢
  rw [hv₁, hv₂]
  field_simp
  ring

end DriftVarCtrlLemma5

/-- **Lemma 5** (Wang–Zenios, p. EC-9). If `v₁ < v₂`, then
`f₁(0, dᴸ₂ Δh₁ + h*₂) = 0` and `f₁(U, dᵁ₁ Δh₁ + h*₂) = 0`. -/
theorem solution (p : Params) (hv : v p .one < v p .two) :
    f1 p 0 (dL2 p * Δh p .one + hstar p .two) = 0 ∧
    f1 p p.U (dU1 p * Δh p .one + hstar p .two) = 0 := by
  constructor
  · -- `f₁(0, d Δh₁ + h*₂) = Δh₁ (1 - d D)` and `dᴸ₂ D = 1`
    rw [DriftVarCtrlLemma5.f1_zero_eq, DriftVarCtrlLemma5.dL2_mul_eq_one p hv, sub_self, mul_zero]
  · -- `f₁(U, d Δh₁ + h*₂) = (σ₁²/σ₂²) Δh₁ (dᵁ₁ - d)`
    rw [DriftVarCtrlLemma5.f1_U_eq, sub_self, mul_zero]
