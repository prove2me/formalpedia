-- Prove2me | solution 1 for gaussianCoefficientEqualsNormalisedLadderDriftProductV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:27:27.207666+00:00
-- url     : https://prove2.me/submissions/7e575a15-733b-4f8c-b1ec-248ab02b65d8

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic
open Filter
open scoped Topology NNReal
set_option autoImplicit false

theorem solution
    (Ψ U D : ℝ → ℂ) (σ c d e : ℝ) (hc : 0 < c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hwh : ∀ θ : ℝ, (c:ℂ)*Ψ θ = U θ * D θ)
    (hψ : Tendsto (fun θ : ℝ => Ψ θ / ((θ^2 : ℝ) : ℂ)) atTop (𝓝 ((σ / 2 : ℝ) : ℂ)))
    (hU : Tendsto (fun θ : ℝ => U θ / (θ:ℂ)) atTop (𝓝 (-Complex.I*(d:ℂ))))
    (hD : Tendsto (fun θ : ℝ => D θ / (θ:ℂ)) atTop (𝓝 (Complex.I*(e:ℂ)))) :
    c * (σ/2) = d*e ∧ (0 < σ ↔ 0 < d ∧ 0 < e) := by
  have eqfun : (fun θ : ℝ => (c:ℂ)*(Ψ θ / ((θ^2:ℝ):ℂ))) =
      (fun θ : ℝ => (U θ / (θ:ℂ))*(D θ/(θ:ℂ))) := by
    funext θ
    rw [← mul_div_assoc,hwh,div_mul_div_comm,Complex.ofReal_pow,pow_two]
  have h := hψ.const_mul (c:ℂ)
  rw [eqfun] at h
  have eqc := tendsto_nhds_unique h (hU.mul hD)
  have hprod : (-Complex.I*(d:ℂ))*(Complex.I*(e:ℂ)) = ↑(d*e) := by
    push_cast
    calc
      _ = -(Complex.I*Complex.I)*((d:ℂ)*(e:ℂ)) := by ring
      _ = _ := by simp
  rw [hprod] at eqc
  have eq : c * (σ/2) = d*e := by exact_mod_cast eqc
  refine ⟨eq,?_⟩
  constructor
  · intro hσ
    have hm : 0 < d*e := eq ▸ (mul_pos hc (half_pos hσ))
    rcases (mul_pos_iff.mp hm) with ha | ha
    · exact ha
    · exact False.elim ((not_lt_of_ge hd) ha.1)
  · rintro ⟨h₁,h₂⟩
    have hm : 0 < c*(σ/2) := eq.symm ▸ (mul_pos h₁ h₂)
    have hhalf := pos_of_mul_pos_right hm hc.le
    linarith
