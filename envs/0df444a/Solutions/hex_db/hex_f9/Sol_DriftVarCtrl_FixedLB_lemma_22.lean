-- Prove2me | solution 1 for DriftVarCtrl.FixedLB.lemma_22
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-08T20:56:16.444778+00:00
-- url     : https://prove2.me/submissions/647cfe3c-037b-4fd8-94e1-7cf7b85ee1b4

import Mathlib
import Definitions.hex_b7.hex_35.Def_DriftVarCtrl_FixedLB_Model
import Definitions.hex_e2.hex_1d.Def_DriftVarCtrl_FixedLB_Constants

open DriftVarCtrl DriftVarCtrl.FixedLB

namespace P2MHole01_0dfb6239
theorem solution (p : Params) (hv : v p Ctrl.one < v p Ctrl.two) : (0 : ℝ) < dL2 p := by
  have hdL2 : dL2 p = 1 / (p.μ₁ / p.μ₂
    + (p.σ₁ ^ 2 / p.σ₂ ^ 2) * (v p .two - v p .one) * (p.U / (1 - Real.exp (-v p .two * p.U)))) := rfl
  rw [hdL2]
  refine one_div_pos.mpr ?_
  -- Denominator is a sum of two positive terms.
  refine add_pos ?_ ?_
  · -- μ₁/μ₂ > 0
    exact div_pos p.hμ₁ p.hμ₂
  · -- (σ₁²/σ₂²)(v₂−v₁)(U/(1−e^{−v₂U})) > 0
    have hsig : 0 < p.σ₁ ^ 2 / p.σ₂ ^ 2 := div_pos (sq_pos_of_pos p.hσ₁) (sq_pos_of_pos p.hσ₂)
    have hsub : 0 < v p .two - v p .one := sub_pos.mpr hv
    have hUexp : 0 < p.U / (1 - Real.exp (-v p .two * p.U)) := by
      refine div_pos p.hU ?_
      have hv2 : 0 < v p .two := by
        unfold v
        rw [Params.mu, Params.sig]
        exact div_pos (mul_pos (by norm_num) p.hμ₂) (sq_pos_of_pos p.hσ₂)
      have hneg : -v p .two * p.U < 0 := by
        have hprod : 0 < v p .two * p.U := mul_pos hv2 p.hU
        rw [neg_mul]
        linarith
      have hexp : Real.exp (-v p .two * p.U) < 1 := by
        rw [Real.exp_lt_one_iff]
        exact hneg
      exact sub_pos.2 hexp
    have h12 : 0 < (p.σ₁ ^ 2 / p.σ₂ ^ 2) * (v p .two - v p .one) := mul_pos hsig hsub
    exact mul_pos h12 hUexp
end P2MHole01_0dfb6239

/-- Endpoint fact 1: under the standing `v₁ < v₂`, the lower endpoint `dᴸ₂` of the interval
(203) is positive, since its denominator `μ₁/μ₂ + (σ₁²/σ₂²)(v₂−v₁)·U/(1−e^{−v₂U})` has two
positive terms (`μ₁, μ₂, U > 0`, `v₂ − v₁ > 0`, `1 − e^{−v₂U} > 0`). -/
theorem l22_dL2_pos (p : Params) (hv : v p .one < v p .two) : 0 < dL2 p := by
  (first | exact P2MHole01_0dfb6239.solution p hv | (apply P2MHole01_0dfb6239.solution <;> assumption))

namespace P2MHole02_84b359d2
/-- Step 2 of the proof of Lemma 22 (SSRN 3667132, p. EC-16): with the model's
`v_i = 2μ_i/σ_i²`, `μ₁·dᵁ₁ = μ₂ − X` where
`X = μ₁·(σ₂²/σ₁²)·(v₂ − v₁)·U·e^{−v₁U}/(1 − e^{−v₁U})`; under the standing
`v₁ < v₂` every factor of `X` is positive, hence `μ₁·dᵁ₁ < μ₂`. -/
theorem solution (p : Params) (hv : v p Ctrl.one < v p Ctrl.two) : p.μ₁ * dU1 p < p.μ₂ := by
  -- v₁ = 2μ₁/σ₁² > 0
  have hv1 : 0 < v p .one := by
    rw [v]
    apply div_pos
    · apply mul_pos
      · norm_num
      · exact p.hμ₁
    · exact pow_pos p.hσ₁ 2
  -- since v₁U > 0, e^{−v₁U} < 1
  have h1 : 0 < 1 - Real.exp (-(v p .one * p.U)) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    nlinarith [hv1, p.hU]
  -- v₂ − v₁ > 0 (the standing hypothesis)
  have hD : 0 < v p .two - v p .one := sub_pos.2 hv
  -- the fraction U·e^{−v₁U}/(1 − e^{−v₁U}) is positive
  have hA : 0 < p.U * Real.exp (-(v p .one * p.U)) / (1 - Real.exp (-(v p .one * p.U))) :=
    div_pos (mul_pos p.hU (Real.exp_pos _)) h1
  -- X = μ₁·(σ₂²/σ₁²)·(v₂ − v₁)·A is positive
  have hX : 0 < p.μ₁ * ((p.σ₂ ^ 2 / p.σ₁ ^ 2) * (v p .two - v p .one) *
      (p.U * Real.exp (-(v p .one * p.U)) / (1 - Real.exp (-(v p .one * p.U))))) := by
    refine mul_pos p.hμ₁ ?_
    refine mul_pos (mul_pos (div_pos (pow_pos p.hσ₂ 2) (pow_pos p.hσ₁ 2)) hD) hA
  -- μ₁·dᵁ₁ = μ₂ − X
  rw [dU1]
  simp only [neg_mul, mul_neg, mul_add]
  have h2 : p.μ₁ * (p.μ₂ / p.μ₁) = p.μ₂ := by
    field_simp [p.hμ₁.ne']
  rw [h2]
  linarith [hX]
end P2MHole02_84b359d2

-- riskiest
/-- Endpoint fact 2: under the standing `v₁ < v₂`, `μ₁·dᵁ₁ < μ₂`, i.e. the upper endpoint `dᵁ₁`
satisfies `dᵁ₁ < μ₂/μ₁`, since `dᵁ₁ = μ₂/μ₁ − (σ₂²/σ₁²)(v₂−v₁)·U·e^{−v₁U}/(1−e^{−v₁U})` and
the subtracted term is positive (`v₁, U > 0`, `v₂ − v₁ > 0`, `1 − e^{−v₁U} > 0`). -/
theorem l22_dU1_mu (p : Params) (hv : v p .one < v p .two) : p.μ₁ * dU1 p < p.μ₂ := by
  (first | exact P2MHole02_84b359d2.solution p hv | (apply P2MHole02_84b359d2.solution <;> assumption))

/-- Lemma 22 (Wang, Zenios, New Venture Creation: A Drift-Variance Diffusion Control Model, SSRN 3667132 (working paper, sha256 2d7a57ba…), p. EC-32, (203)–(204)). Let `h₁ > h*₁` and
`h₂ ∈ (dᴸ₂Δh₁ + h*₂, dᵁ₁Δh₁ + h*₂)`. Then `Mμ₂ + h₂U > 0` and `h₂μ₁ − μ₂h₁ < 0`.

Formalization Note: the control-2 cost is the free argument `h₂'` (as in Lemmas 4–10), `h₁ = p.h₁`.
(204) is printed with `≤ 0`; its proof shows `< 0` and Lemma 9's proof uses the strict form, so the
strict form is stated. The standing `v₁ < v₂` (p. 12) is the hypothesis `hv`. -/
theorem solution (p : Params) (hv : v p .one < v p .two) (h1 : 0 < Δh p .one) (h₂' : ℝ)
    (h₂mem : h₂' ∈ Set.Ioo (dL2 p * Δh p .one + hstar p .two) (dU1 p * Δh p .one + hstar p .two)) :
    0 < p.M * p.μ₂ + h₂' * p.U ∧ h₂' * p.μ₁ - p.μ₂ * p.h₁ < 0 := by
  have hdL : 0 < dL2 p := l22_dL2_pos p hv
  have hdU : p.μ₁ * dU1 p < p.μ₂ := l22_dU1_mu p hv
  obtain ⟨hLo, hHi⟩ := h₂mem
  -- glue: rewrite the targets in terms of the deviations Δh (since h*ᵢ = −Mμᵢ/U)
  have idA : p.M * p.μ₂ + h₂' * p.U = p.U * (h₂' - hstar p .two) := by
    have hm2 : p.μ₂ = p.mu .two := rfl
    simp only [hstar, hm2]
    field_simp [show p.U ≠ 0 from ne_of_gt p.hU]
    ring
  have idB : h₂' * p.μ₁ - p.μ₂ * p.h₁ =
      p.μ₁ * (h₂' - hstar p .two) - p.μ₂ * (p.h₁ - hstar p .one) := by
    have hm1 : p.μ₁ = p.mu .one := rfl
    have hm2 : p.μ₂ = p.mu .two := rfl
    simp only [hstar, hm1, hm2]
    field_simp [show p.U ≠ 0 from ne_of_gt p.hU]
    ring
  -- glue: Δh₁ is by definition h₁ − h*₁ (for linarith, which does not unfold defs)
  have hDh1 : Δh p .one = p.h₁ - hstar p .one := rfl
  -- first conjunct: the lower endpoint gives h₂' > h*₂
  have hDh2pos : 0 < h₂' - hstar p .two := by
    have : 0 < dL2 p * Δh p .one := mul_pos hdL h1
    linarith
  -- second conjunct: the upper endpoint gives h₂' − h*₂ < dᵁ₁Δh₁
  have hDh2lt : h₂' - hstar p .two < dU1 p * Δh p .one := by
    linarith
  constructor
  · rw [idA]
    exact mul_pos p.hU hDh2pos
  · rw [idB]
    have hlt : p.μ₁ * (h₂' - hstar p .two) < p.μ₂ * (p.h₁ - hstar p .one) := by
      calc
        p.μ₁ * (h₂' - hstar p .two)
            < p.μ₁ * (dU1 p * Δh p .one) := mul_lt_mul_of_pos_left hDh2lt p.hμ₁
        _ = (p.μ₁ * dU1 p) * Δh p .one := by ring
        _ < p.μ₂ * Δh p .one := mul_lt_mul_of_pos_right hdU h1
        _ = p.μ₂ * (p.h₁ - hstar p .one) := by rw [hDh1]
    linarith
