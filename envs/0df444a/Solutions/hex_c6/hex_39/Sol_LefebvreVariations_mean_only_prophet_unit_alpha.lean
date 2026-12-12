-- Prove2me | solution 1 for LefebvreVariations.mean_only_prophet_unit_alpha
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-12T01:07:17.363091+00:00
-- url     : https://prove2.me/submissions/99978511-c4a7-4c0a-bd26-905ba9807eed

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 6400000


/-- The case `α = 1` of `MeanOnlyProphet.eq_A_10` (Inequality (A.10) of Feng, Jin, Wu, Xiang, *Mean-only Prophet
Inequalities*, arXiv:2610.24711): with `p∗ := e^{−z} (1 − ξ + ξ e^{−z})` and `s := e^{−(1+ξ) z}`, for `ξ ∈ [0, 1]`
and `z > 0`,
`(1 + √(1 + e^{−z})) · (1 + ξ) (p∗ − s) / (1 − p∗) ≤ 9/64`.
Source: the inequality as quoted on the platform. A grid search over `ξ ∈ [0,1]`, `z ∈ (0, 10)` gives a maximum of
about `0.1239` (at `ξ ≈ 1/2`, `z ≈ 1.04`), below `9/64 = 0.1406`; at `ξ = 0` and `ξ = 1` the left side is `0`. -/
theorem solution (ξ z : ℝ) (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hz : 0 < z) :
    let pstar := Real.exp (-1 * z) * (1 - ξ + ξ * Real.exp (-z))
    let s := Real.exp (-(1 + ξ) * z)
    (1 + Real.sqrt (1 + Real.exp (-z))) * ((1 + ξ) * (pstar - s) / (1 - pstar)) ≤ 9 / 64 := by
  intro pstar s
  have hξ0 : (0:ℝ) ≤ ξ := hξ.1
  have hξ1 : ξ ≤ 1 := hξ.2
  set a := Real.exp (-z) with ha_def
  set u := Real.exp (-z/2) with hu_def
  have ha_pos : 0 < a := Real.exp_pos _
  have ha1 : a < 1 := by
    rw [ha_def]
    have h := Real.exp_lt_exp.mpr (show (-z) < 0 by linarith)
    simpa using h
  have hu_pos : 0 < u := Real.exp_pos _
  have hu1 : u < 1 := by
    rw [hu_def]
    have h := Real.exp_lt_exp.mpr (show (-z/2) < 0 by linarith)
    simpa using h
  have hu_sq : u^2 = a := by
    rw [hu_def, ha_def, pow_two, ← Real.exp_add]
    congr 1
    ring
  set eξ := Real.exp (-ξ * z) with heξ_def
  have hpstar : pstar = a * (1 - ξ + ξ * a) := by
    have h1 : (-1:ℝ) * z = -z := by ring
    show Real.exp (-1 * z) * (1 - ξ + ξ * Real.exp (-z)) = a * (1 - ξ + ξ * a)
    rw [h1, ha_def]
  have hs_eq : s = a * eξ := by
    show Real.exp (-(1 + ξ) * z) = a * eξ
    rw [ha_def, heξ_def, ← Real.exp_add]
    congr 1
    ring
  set G := 1 - ξ + ξ * a - eξ with hG_def
  have hps : pstar - s = a * G := by rw [hpstar, hs_eq, hG_def]; ring
  have hden_eq : 1 - pstar = (1 - a) * (1 + a * ξ) := by rw [hpstar]; ring
  have hden_pos : (0:ℝ) < (1 - a) * (1 + a * ξ) := by
    have h1 : (0:ℝ) ≤ a * ξ := mul_nonneg ha_pos.le hξ0
    positivity
  have hG_nonneg : (0:ℝ) ≤ G := by
    have hconv := convexOn_exp.2 (Set.mem_univ (-z)) (Set.mem_univ (0:ℝ)) hξ0
      (sub_nonneg.mpr hξ1) (by ring)
    simp only [smul_eq_mul, Real.exp_zero] at hconv
    have he1 : ξ * (-z) + (1 - ξ) * (0:ℝ) = -ξ * z := by ring
    rw [he1] at hconv
    rw [← heξ_def, ← ha_def] at hconv
    rw [hG_def]
    linarith
  set t := 1 - u with ht_def
  have ht0 : (0:ℝ) < t := by rw [ht_def]; linarith
  have ht1 : t < 1 := by rw [ht_def]; linarith [hu_pos]
  have h1t : (1:ℝ) - t = u := by rw [ht_def]; ring
  have hlogu : -Real.log u = z/2 := by rw [hu_def, Real.log_exp]; ring
  have hlog_low : t + t^2/2 + t^3/3 ≤ z/2 := by
    have hraw : t + t^2/2 + t^3/3 ≤ -Real.log (1 - t) := by
      have hderiv : ∀ x : ℝ, x < 1 →
          HasDerivAt (fun x => -Real.log (1 - x) - (x + x^2/2 + x^3/3)) (x^3/(1-x)) x := by
        intro x hx
        have hne : (1:ℝ) - x ≠ 0 := by linarith
        have hlog : HasDerivAt (fun x => Real.log (1 - x)) (-1/(1-x)) x := by
          have h := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).log hne
          simpa [Pi.sub_def] using h
        have hpoly : HasDerivAt (fun x : ℝ => x + x^2/2 + x^3/3) (1 + x + x^2) x := by
          have h2 := ((hasDerivAt_id' x).add (((hasDerivAt_id' x).pow 2).div_const 2)).add
            (((hasDerivAt_id' x).pow 3).div_const 3)
          simpa [Pi.add_def] using h2
        have h := hlog.neg.sub hpoly
        have heq : -(-1/(1-x)) - (1 + x + x^2) = x^3/(1-x) := by
          field_simp
          ring
        rw [heq] at h
        simpa [Pi.sub_def, Pi.neg_def] using h
      have hmono : MonotoneOn (fun x => -Real.log (1 - x) - (x + x^2/2 + x^3/3)) (Set.Icc 0 t) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        · apply ContinuousOn.sub
          · apply ContinuousOn.neg
            apply ContinuousOn.log
            · exact (continuousOn_const.sub continuousOn_id)
            · intro x hx
              have hx1 : x ≤ t := hx.2
              linarith
          · exact ((by continuity : Continuous fun x : ℝ => x + x^2/2 + x^3/3)).continuousOn
        · intro x hx
          have hxIcc : x ∈ Set.Icc 0 t := interior_subset hx
          have hx1 : x < 1 := by linarith [hxIcc.2]
          exact (hderiv x hx1).differentiableAt.differentiableWithinAt
        · intro x hx
          have hxIcc : x ∈ Set.Icc 0 t := interior_subset hx
          have hx1 : x < 1 := by linarith [hxIcc.2]
          rw [(hderiv x hx1).deriv]
          exact div_nonneg (pow_nonneg hxIcc.1 3) (by linarith)
      have hle := hmono (Set.mem_Icc.mpr ⟨le_refl 0, ht0.le⟩) (Set.mem_Icc.mpr ⟨ht0.le, le_refl t⟩) ht0.le
      simp only [Real.log_one, sub_zero, neg_zero] at hle
      simp at hle
      linarith
    rw [h1t, hlogu] at hraw
    exact hraw
  have hlog_high : z/2 ≤ t + t^2/2 + t^3/3 + t^4/(4*u) := by
    have hraw : -Real.log (1 - t) ≤ t + t^2/2 + t^3/3 + t^4/(4*(1-t)) := by
      have hderiv : ∀ x : ℝ, x < 1 →
          HasDerivAt (fun x => (x + x^2/2 + x^3/3 + x^4/(4*(1-x))) + Real.log (1-x))
            (x^4/(4*(1-x)^2)) x := by
        intro x hx
        have hne : (1:ℝ) - x ≠ 0 := by linarith
        have hlog : HasDerivAt (fun x => Real.log (1 - x)) (-1/(1-x)) x := by
          have h := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).log hne
          simpa [Pi.sub_def] using h
        have hpoly : HasDerivAt (fun x : ℝ => x + x^2/2 + x^3/3) (1 + x + x^2) x := by
          have h2 := ((hasDerivAt_id' x).add (((hasDerivAt_id' x).pow 2).div_const 2)).add
            (((hasDerivAt_id' x).pow 3).div_const 3)
          simpa [Pi.add_def] using h2
        have hfrac : HasDerivAt (fun x : ℝ => x^4/(4*(1-x))) ((4*x^3*(1-x) + x^4) / (4*(1-x)^2)) x := by
          have hnum := (hasDerivAt_id' x).pow 4
          have hden : HasDerivAt (fun x : ℝ => 4*(1-x)) (-4) x := by
            have hh := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).const_mul 4
            simpa [Pi.mul_def, Pi.sub_def] using hh
          have h := hnum.div hden (by simp [hne])
          convert h using 1 <;> try rfl
          simp only [Pi.pow_apply]
          field_simp [hne]
          ring
        have h := (hpoly.add hfrac).add hlog
        have heq : (1 + x + x^2) + ((4*x^3*(1-x) + x^4) / (4*(1-x)^2)) + (-1/(1-x))
            = x^4/(4*(1-x)^2) := by
          field_simp [hne]
          ring
        rw [heq] at h
        simpa [Pi.add_def] using h
      have hmono : MonotoneOn (fun x => (x + x^2/2 + x^3/3 + x^4/(4*(1-x))) + Real.log (1-x))
          (Set.Icc 0 t) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        · apply ContinuousOn.add
          · apply ContinuousOn.add
            · exact ((by continuity : Continuous fun x : ℝ => x + x^2/2 + x^3/3)).continuousOn
            · apply ContinuousOn.div
              · exact continuousOn_pow 4
              · exact (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
              · intro x hx
                have hx1 : x ≤ t := hx.2
                simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
                linarith
          · apply ContinuousOn.log
            · exact (continuousOn_const.sub continuousOn_id)
            · intro x hx
              have hx1 : x ≤ t := hx.2
              linarith
        · intro x hx
          have hxIcc : x ∈ Set.Icc 0 t := interior_subset hx
          have hx1 : x < 1 := by linarith [hxIcc.2]
          exact (hderiv x hx1).differentiableAt.differentiableWithinAt
        · intro x hx
          have hxIcc : x ∈ Set.Icc 0 t := interior_subset hx
          have hx1 : x < 1 := by linarith [hxIcc.2]
          rw [(hderiv x hx1).deriv]
          exact div_nonneg (pow_nonneg hxIcc.1 4) (by positivity)
      have hle := hmono (Set.mem_Icc.mpr ⟨le_refl 0, ht0.le⟩) (Set.mem_Icc.mpr ⟨ht0.le, le_refl t⟩) ht0.le
      simp at hle
      linarith
    rw [h1t] at hraw
    rw [← hlogu]
    exact hraw
  have heξ_lb : u * (1 - (ξ - 1/2) * z) ≤ eξ := by
    have hexp_eq : eξ = u * Real.exp (-(ξ - 1/2) * z) := by
      rw [heξ_def, hu_def, ← Real.exp_add]
      congr 1
      ring
    rw [hexp_eq]
    have h1 := Real.add_one_le_exp (-(ξ - 1/2) * z)
    have h2 : (1:ℝ) - (ξ - 1/2) * z ≤ Real.exp (-(ξ - 1/2) * z) := by linarith
    exact mul_le_mul_of_nonneg_left h2 hu_pos.le
  have hG_le_base : G ≤ 1 - ξ + ξ * u^2 - u + 2 * u * (ξ - 1/2) * (z/2) := by
    have h1 : G ≤ 1 - ξ + ξ * a - u * (1 - (ξ - 1/2) * z) := by
      rw [hG_def]; linarith [heξ_lb]
    have h2 : (1:ℝ) - ξ + ξ * a - u * (1 - (ξ - 1/2) * z)
        = 1 - ξ + ξ * u^2 - u + 2 * u * (ξ - 1/2) * (z/2) := by rw [← hu_sq]; ring
    linarith
  have hpoly_high : (2 + u^2/2) * (1 + ξ) * u^2 *
        (u * (1 - ξ + ξ * u^2 - u)
          + 2 * u^2 * (ξ - 1/2) * ((1 - u) + (1 - u)^2/2 + (1 - u)^3/3)
          + (ξ - 1/2) * (1 - u)^4 / 2)
      ≤ 9/64 * (1 - u^2) * (1 + u^2 * ξ) * u := by
    have hu1' : (0:ℝ) ≤ 1 - u := by linarith
    have hξ1' : (0:ℝ) ≤ 1 - ξ := by linarith
    have a1_0 : (0:ℝ) ≤ u^1*(1-u)^20*ξ^0*(1-ξ)^2 := by positivity
    have a1_1 : (0:ℝ) ≤ u^1*(1-u)^20*ξ^1*(1-ξ)^1 := by positivity
    have a1_2 : (0:ℝ) ≤ u^1*(1-u)^20*ξ^2*(1-ξ)^0 := by positivity
    have a2_0 : (0:ℝ) ≤ u^2*(1-u)^19*ξ^0*(1-ξ)^2 := by positivity
    have a2_1 : (0:ℝ) ≤ u^2*(1-u)^19*ξ^1*(1-ξ)^1 := by positivity
    have a2_2 : (0:ℝ) ≤ u^2*(1-u)^19*ξ^2*(1-ξ)^0 := by positivity
    have a3_0 : (0:ℝ) ≤ u^3*(1-u)^18*ξ^0*(1-ξ)^2 := by positivity
    have a3_1 : (0:ℝ) ≤ u^3*(1-u)^18*ξ^1*(1-ξ)^1 := by positivity
    have a3_2 : (0:ℝ) ≤ u^3*(1-u)^18*ξ^2*(1-ξ)^0 := by positivity
    have a4_0 : (0:ℝ) ≤ u^4*(1-u)^17*ξ^0*(1-ξ)^2 := by positivity
    have a4_1 : (0:ℝ) ≤ u^4*(1-u)^17*ξ^1*(1-ξ)^1 := by positivity
    have a4_2 : (0:ℝ) ≤ u^4*(1-u)^17*ξ^2*(1-ξ)^0 := by positivity
    have a5_0 : (0:ℝ) ≤ u^5*(1-u)^16*ξ^0*(1-ξ)^2 := by positivity
    have a5_1 : (0:ℝ) ≤ u^5*(1-u)^16*ξ^1*(1-ξ)^1 := by positivity
    have a5_2 : (0:ℝ) ≤ u^5*(1-u)^16*ξ^2*(1-ξ)^0 := by positivity
    have a6_0 : (0:ℝ) ≤ u^6*(1-u)^15*ξ^0*(1-ξ)^2 := by positivity
    have a6_1 : (0:ℝ) ≤ u^6*(1-u)^15*ξ^1*(1-ξ)^1 := by positivity
    have a6_2 : (0:ℝ) ≤ u^6*(1-u)^15*ξ^2*(1-ξ)^0 := by positivity
    have a7_0 : (0:ℝ) ≤ u^7*(1-u)^14*ξ^0*(1-ξ)^2 := by positivity
    have a7_1 : (0:ℝ) ≤ u^7*(1-u)^14*ξ^1*(1-ξ)^1 := by positivity
    have a7_2 : (0:ℝ) ≤ u^7*(1-u)^14*ξ^2*(1-ξ)^0 := by positivity
    have a8_0 : (0:ℝ) ≤ u^8*(1-u)^13*ξ^0*(1-ξ)^2 := by positivity
    have a8_1 : (0:ℝ) ≤ u^8*(1-u)^13*ξ^1*(1-ξ)^1 := by positivity
    have a8_2 : (0:ℝ) ≤ u^8*(1-u)^13*ξ^2*(1-ξ)^0 := by positivity
    have a9_0 : (0:ℝ) ≤ u^9*(1-u)^12*ξ^0*(1-ξ)^2 := by positivity
    have a9_1 : (0:ℝ) ≤ u^9*(1-u)^12*ξ^1*(1-ξ)^1 := by positivity
    have a9_2 : (0:ℝ) ≤ u^9*(1-u)^12*ξ^2*(1-ξ)^0 := by positivity
    have a10_0 : (0:ℝ) ≤ u^10*(1-u)^11*ξ^0*(1-ξ)^2 := by positivity
    have a10_1 : (0:ℝ) ≤ u^10*(1-u)^11*ξ^1*(1-ξ)^1 := by positivity
    have a10_2 : (0:ℝ) ≤ u^10*(1-u)^11*ξ^2*(1-ξ)^0 := by positivity
    have a11_0 : (0:ℝ) ≤ u^11*(1-u)^10*ξ^0*(1-ξ)^2 := by positivity
    have a11_1 : (0:ℝ) ≤ u^11*(1-u)^10*ξ^1*(1-ξ)^1 := by positivity
    have a11_2 : (0:ℝ) ≤ u^11*(1-u)^10*ξ^2*(1-ξ)^0 := by positivity
    have a12_0 : (0:ℝ) ≤ u^12*(1-u)^9*ξ^0*(1-ξ)^2 := by positivity
    have a12_1 : (0:ℝ) ≤ u^12*(1-u)^9*ξ^1*(1-ξ)^1 := by positivity
    have a12_2 : (0:ℝ) ≤ u^12*(1-u)^9*ξ^2*(1-ξ)^0 := by positivity
    have a13_0 : (0:ℝ) ≤ u^13*(1-u)^8*ξ^0*(1-ξ)^2 := by positivity
    have a13_1 : (0:ℝ) ≤ u^13*(1-u)^8*ξ^1*(1-ξ)^1 := by positivity
    have a13_2 : (0:ℝ) ≤ u^13*(1-u)^8*ξ^2*(1-ξ)^0 := by positivity
    have a14_0 : (0:ℝ) ≤ u^14*(1-u)^7*ξ^0*(1-ξ)^2 := by positivity
    have a14_1 : (0:ℝ) ≤ u^14*(1-u)^7*ξ^1*(1-ξ)^1 := by positivity
    have a14_2 : (0:ℝ) ≤ u^14*(1-u)^7*ξ^2*(1-ξ)^0 := by positivity
    have a15_0 : (0:ℝ) ≤ u^15*(1-u)^6*ξ^0*(1-ξ)^2 := by positivity
    have a15_1 : (0:ℝ) ≤ u^15*(1-u)^6*ξ^1*(1-ξ)^1 := by positivity
    have a15_2 : (0:ℝ) ≤ u^15*(1-u)^6*ξ^2*(1-ξ)^0 := by positivity
    have a16_0 : (0:ℝ) ≤ u^16*(1-u)^5*ξ^0*(1-ξ)^2 := by positivity
    have a16_1 : (0:ℝ) ≤ u^16*(1-u)^5*ξ^1*(1-ξ)^1 := by positivity
    have a16_2 : (0:ℝ) ≤ u^16*(1-u)^5*ξ^2*(1-ξ)^0 := by positivity
    have a17_0 : (0:ℝ) ≤ u^17*(1-u)^4*ξ^0*(1-ξ)^2 := by positivity
    have a17_1 : (0:ℝ) ≤ u^17*(1-u)^4*ξ^1*(1-ξ)^1 := by positivity
    have a17_2 : (0:ℝ) ≤ u^17*(1-u)^4*ξ^2*(1-ξ)^0 := by positivity
    have a18_0 : (0:ℝ) ≤ u^18*(1-u)^3*ξ^0*(1-ξ)^2 := by positivity
    have a18_1 : (0:ℝ) ≤ u^18*(1-u)^3*ξ^1*(1-ξ)^1 := by positivity
    have a18_2 : (0:ℝ) ≤ u^18*(1-u)^3*ξ^2*(1-ξ)^0 := by positivity
    have a19_0 : (0:ℝ) ≤ u^19*(1-u)^2*ξ^0*(1-ξ)^2 := by positivity
    have a19_1 : (0:ℝ) ≤ u^19*(1-u)^2*ξ^1*(1-ξ)^1 := by positivity
    have a19_2 : (0:ℝ) ≤ u^19*(1-u)^2*ξ^2*(1-ξ)^0 := by positivity
    have a20_0 : (0:ℝ) ≤ u^20*(1-u)^1*ξ^0*(1-ξ)^2 := by positivity
    have a20_1 : (0:ℝ) ≤ u^20*(1-u)^1*ξ^1*(1-ξ)^1 := by positivity
    have a20_2 : (0:ℝ) ≤ u^20*(1-u)^1*ξ^2*(1-ξ)^0 := by positivity
    linarith [a1_0, a1_1, a1_2, a2_0, a2_1, a2_2, a3_0, a3_1, a3_2, a4_0, a4_1, a4_2,
      a5_0, a5_1, a5_2, a6_0, a6_1, a6_2, a7_0, a7_1, a7_2, a8_0, a8_1, a8_2,
      a9_0, a9_1, a9_2, a10_0, a10_1, a10_2, a11_0, a11_1, a11_2, a12_0, a12_1, a12_2,
      a13_0, a13_1, a13_2, a14_0, a14_1, a14_2, a15_0, a15_1, a15_2, a16_0, a16_1, a16_2,
      a17_0, a17_1, a17_2, a18_0, a18_1, a18_2, a19_0, a19_1, a19_2, a20_0, a20_1, a20_2]
  have hpoly_low : (2 + u^2/2) * (1 + ξ) * u^2 *
        (u * (1 - ξ + ξ * u^2 - u)
          + 2 * u^2 * (ξ - 1/2) * ((1 - u) + (1 - u)^2/2 + (1 - u)^3/3))
      ≤ 9/64 * (1 - u^2) * (1 + u^2 * ξ) * u := by
    have hu1' : (0:ℝ) ≤ 1 - u := by linarith
    have hξ1' : (0:ℝ) ≤ 1 - ξ := by linarith
    have b1_0 : (0:ℝ) ≤ u^1*(1-u)^21*ξ^0*(1-ξ)^3 := by positivity
    have b1_1 : (0:ℝ) ≤ u^1*(1-u)^21*ξ^1*(1-ξ)^2 := by positivity
    have b1_2 : (0:ℝ) ≤ u^1*(1-u)^21*ξ^2*(1-ξ)^1 := by positivity
    have b1_3 : (0:ℝ) ≤ u^1*(1-u)^21*ξ^3*(1-ξ)^0 := by positivity
    have b2_0 : (0:ℝ) ≤ u^2*(1-u)^20*ξ^0*(1-ξ)^3 := by positivity
    have b2_1 : (0:ℝ) ≤ u^2*(1-u)^20*ξ^1*(1-ξ)^2 := by positivity
    have b2_2 : (0:ℝ) ≤ u^2*(1-u)^20*ξ^2*(1-ξ)^1 := by positivity
    have b2_3 : (0:ℝ) ≤ u^2*(1-u)^20*ξ^3*(1-ξ)^0 := by positivity
    have b3_0 : (0:ℝ) ≤ u^3*(1-u)^19*ξ^0*(1-ξ)^3 := by positivity
    have b3_1 : (0:ℝ) ≤ u^3*(1-u)^19*ξ^1*(1-ξ)^2 := by positivity
    have b3_2 : (0:ℝ) ≤ u^3*(1-u)^19*ξ^2*(1-ξ)^1 := by positivity
    have b3_3 : (0:ℝ) ≤ u^3*(1-u)^19*ξ^3*(1-ξ)^0 := by positivity
    have b4_0 : (0:ℝ) ≤ u^4*(1-u)^18*ξ^0*(1-ξ)^3 := by positivity
    have b4_1 : (0:ℝ) ≤ u^4*(1-u)^18*ξ^1*(1-ξ)^2 := by positivity
    have b4_2 : (0:ℝ) ≤ u^4*(1-u)^18*ξ^2*(1-ξ)^1 := by positivity
    have b4_3 : (0:ℝ) ≤ u^4*(1-u)^18*ξ^3*(1-ξ)^0 := by positivity
    have b5_0 : (0:ℝ) ≤ u^5*(1-u)^17*ξ^0*(1-ξ)^3 := by positivity
    have b5_1 : (0:ℝ) ≤ u^5*(1-u)^17*ξ^1*(1-ξ)^2 := by positivity
    have b5_2 : (0:ℝ) ≤ u^5*(1-u)^17*ξ^2*(1-ξ)^1 := by positivity
    have b5_3 : (0:ℝ) ≤ u^5*(1-u)^17*ξ^3*(1-ξ)^0 := by positivity
    have b6_0 : (0:ℝ) ≤ u^6*(1-u)^16*ξ^0*(1-ξ)^3 := by positivity
    have b6_1 : (0:ℝ) ≤ u^6*(1-u)^16*ξ^1*(1-ξ)^2 := by positivity
    have b6_2 : (0:ℝ) ≤ u^6*(1-u)^16*ξ^2*(1-ξ)^1 := by positivity
    have b6_3 : (0:ℝ) ≤ u^6*(1-u)^16*ξ^3*(1-ξ)^0 := by positivity
    have b7_0 : (0:ℝ) ≤ u^7*(1-u)^15*ξ^0*(1-ξ)^3 := by positivity
    have b7_1 : (0:ℝ) ≤ u^7*(1-u)^15*ξ^1*(1-ξ)^2 := by positivity
    have b7_2 : (0:ℝ) ≤ u^7*(1-u)^15*ξ^2*(1-ξ)^1 := by positivity
    have b7_3 : (0:ℝ) ≤ u^7*(1-u)^15*ξ^3*(1-ξ)^0 := by positivity
    have b8_0 : (0:ℝ) ≤ u^8*(1-u)^14*ξ^0*(1-ξ)^3 := by positivity
    have b8_1 : (0:ℝ) ≤ u^8*(1-u)^14*ξ^1*(1-ξ)^2 := by positivity
    have b8_2 : (0:ℝ) ≤ u^8*(1-u)^14*ξ^2*(1-ξ)^1 := by positivity
    have b8_3 : (0:ℝ) ≤ u^8*(1-u)^14*ξ^3*(1-ξ)^0 := by positivity
    have b9_0 : (0:ℝ) ≤ u^9*(1-u)^13*ξ^0*(1-ξ)^3 := by positivity
    have b9_1 : (0:ℝ) ≤ u^9*(1-u)^13*ξ^1*(1-ξ)^2 := by positivity
    have b9_2 : (0:ℝ) ≤ u^9*(1-u)^13*ξ^2*(1-ξ)^1 := by positivity
    have b9_3 : (0:ℝ) ≤ u^9*(1-u)^13*ξ^3*(1-ξ)^0 := by positivity
    have b10_0 : (0:ℝ) ≤ u^10*(1-u)^12*ξ^0*(1-ξ)^3 := by positivity
    have b10_1 : (0:ℝ) ≤ u^10*(1-u)^12*ξ^1*(1-ξ)^2 := by positivity
    have b10_2 : (0:ℝ) ≤ u^10*(1-u)^12*ξ^2*(1-ξ)^1 := by positivity
    have b10_3 : (0:ℝ) ≤ u^10*(1-u)^12*ξ^3*(1-ξ)^0 := by positivity
    have b11_0 : (0:ℝ) ≤ u^11*(1-u)^11*ξ^0*(1-ξ)^3 := by positivity
    have b11_1 : (0:ℝ) ≤ u^11*(1-u)^11*ξ^1*(1-ξ)^2 := by positivity
    have b11_2 : (0:ℝ) ≤ u^11*(1-u)^11*ξ^2*(1-ξ)^1 := by positivity
    have b11_3 : (0:ℝ) ≤ u^11*(1-u)^11*ξ^3*(1-ξ)^0 := by positivity
    have b12_0 : (0:ℝ) ≤ u^12*(1-u)^10*ξ^0*(1-ξ)^3 := by positivity
    have b12_1 : (0:ℝ) ≤ u^12*(1-u)^10*ξ^1*(1-ξ)^2 := by positivity
    have b12_2 : (0:ℝ) ≤ u^12*(1-u)^10*ξ^2*(1-ξ)^1 := by positivity
    have b12_3 : (0:ℝ) ≤ u^12*(1-u)^10*ξ^3*(1-ξ)^0 := by positivity
    have b13_0 : (0:ℝ) ≤ u^13*(1-u)^9*ξ^0*(1-ξ)^3 := by positivity
    have b13_1 : (0:ℝ) ≤ u^13*(1-u)^9*ξ^1*(1-ξ)^2 := by positivity
    have b13_2 : (0:ℝ) ≤ u^13*(1-u)^9*ξ^2*(1-ξ)^1 := by positivity
    have b13_3 : (0:ℝ) ≤ u^13*(1-u)^9*ξ^3*(1-ξ)^0 := by positivity
    have b14_0 : (0:ℝ) ≤ u^14*(1-u)^8*ξ^0*(1-ξ)^3 := by positivity
    have b14_1 : (0:ℝ) ≤ u^14*(1-u)^8*ξ^1*(1-ξ)^2 := by positivity
    have b14_2 : (0:ℝ) ≤ u^14*(1-u)^8*ξ^2*(1-ξ)^1 := by positivity
    have b14_3 : (0:ℝ) ≤ u^14*(1-u)^8*ξ^3*(1-ξ)^0 := by positivity
    have b15_0 : (0:ℝ) ≤ u^15*(1-u)^7*ξ^0*(1-ξ)^3 := by positivity
    have b15_1 : (0:ℝ) ≤ u^15*(1-u)^7*ξ^1*(1-ξ)^2 := by positivity
    have b15_2 : (0:ℝ) ≤ u^15*(1-u)^7*ξ^2*(1-ξ)^1 := by positivity
    have b15_3 : (0:ℝ) ≤ u^15*(1-u)^7*ξ^3*(1-ξ)^0 := by positivity
    have b16_0 : (0:ℝ) ≤ u^16*(1-u)^6*ξ^0*(1-ξ)^3 := by positivity
    have b16_1 : (0:ℝ) ≤ u^16*(1-u)^6*ξ^1*(1-ξ)^2 := by positivity
    have b16_2 : (0:ℝ) ≤ u^16*(1-u)^6*ξ^2*(1-ξ)^1 := by positivity
    have b16_3 : (0:ℝ) ≤ u^16*(1-u)^6*ξ^3*(1-ξ)^0 := by positivity
    have b17_0 : (0:ℝ) ≤ u^17*(1-u)^5*ξ^0*(1-ξ)^3 := by positivity
    have b17_1 : (0:ℝ) ≤ u^17*(1-u)^5*ξ^1*(1-ξ)^2 := by positivity
    have b17_2 : (0:ℝ) ≤ u^17*(1-u)^5*ξ^2*(1-ξ)^1 := by positivity
    have b17_3 : (0:ℝ) ≤ u^17*(1-u)^5*ξ^3*(1-ξ)^0 := by positivity
    have b18_0 : (0:ℝ) ≤ u^18*(1-u)^4*ξ^0*(1-ξ)^3 := by positivity
    have b18_1 : (0:ℝ) ≤ u^18*(1-u)^4*ξ^1*(1-ξ)^2 := by positivity
    have b18_2 : (0:ℝ) ≤ u^18*(1-u)^4*ξ^2*(1-ξ)^1 := by positivity
    have b18_3 : (0:ℝ) ≤ u^18*(1-u)^4*ξ^3*(1-ξ)^0 := by positivity
    have b19_0 : (0:ℝ) ≤ u^19*(1-u)^3*ξ^0*(1-ξ)^3 := by positivity
    have b19_1 : (0:ℝ) ≤ u^19*(1-u)^3*ξ^1*(1-ξ)^2 := by positivity
    have b19_2 : (0:ℝ) ≤ u^19*(1-u)^3*ξ^2*(1-ξ)^1 := by positivity
    have b19_3 : (0:ℝ) ≤ u^19*(1-u)^3*ξ^3*(1-ξ)^0 := by positivity
    have b20_0 : (0:ℝ) ≤ u^20*(1-u)^2*ξ^0*(1-ξ)^3 := by positivity
    have b20_1 : (0:ℝ) ≤ u^20*(1-u)^2*ξ^1*(1-ξ)^2 := by positivity
    have b20_2 : (0:ℝ) ≤ u^20*(1-u)^2*ξ^2*(1-ξ)^1 := by positivity
    have b20_3 : (0:ℝ) ≤ u^20*(1-u)^2*ξ^3*(1-ξ)^0 := by positivity
    have b21_0 : (0:ℝ) ≤ u^21*(1-u)^1*ξ^0*(1-ξ)^3 := by positivity
    have b21_1 : (0:ℝ) ≤ u^21*(1-u)^1*ξ^1*(1-ξ)^2 := by positivity
    have b21_2 : (0:ℝ) ≤ u^21*(1-u)^1*ξ^2*(1-ξ)^1 := by positivity
    have b21_3 : (0:ℝ) ≤ u^21*(1-u)^1*ξ^3*(1-ξ)^0 := by positivity
    linarith [b1_0, b1_1, b1_2, b1_3, b2_0, b2_1, b2_2, b2_3, b3_0, b3_1, b3_2, b3_3,
      b4_0, b4_1, b4_2, b4_3, b5_0, b5_1, b5_2, b5_3, b6_0, b6_1, b6_2, b6_3,
      b7_0, b7_1, b7_2, b7_3, b8_0, b8_1, b8_2, b8_3, b9_0, b9_1, b9_2, b9_3,
      b10_0, b10_1, b10_2, b10_3, b11_0, b11_1, b11_2, b11_3, b12_0, b12_1, b12_2, b12_3,
      b13_0, b13_1, b13_2, b13_3, b14_0, b14_1, b14_2, b14_3, b15_0, b15_1, b15_2, b15_3,
      b16_0, b16_1, b16_2, b16_3, b17_0, b17_1, b17_2, b17_3, b18_0, b18_1, b18_2, b18_3,
      b19_0, b19_1, b19_2, b19_3, b20_0, b20_1, b20_2, b20_3, b21_0, b21_1, b21_2, b21_3]
  have hsqrt : (1:ℝ) + Real.sqrt (1 + a) ≤ 2 + a/2 := by
    have hle : (1:ℝ) + a ≤ (1 + a/2)^2 := by nlinarith [ha_pos.le, sq_nonneg a]
    have h1 := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_sq (by linarith [ha_pos.le])] at h1
    linarith
  have hE_eq : (1 + Real.sqrt (1 + a)) * ((1 + ξ) * (pstar - s) / (1 - pstar))
      = (1 + Real.sqrt (1 + a)) * (1 + ξ) * a * G / ((1 - a) * (1 + a * ξ)) := by
    rw [hps, hden_eq]; ring
  rw [hE_eq]
  rw [div_le_iff₀ hden_pos]
  by_cases hcase : (1:ℝ)/2 ≤ ξ
  · set Gup := 1 - ξ + ξ * u^2 - u
      + 2 * u * (ξ - 1/2) * (t + t^2/2 + t^3/3 + t^4/(4*u)) with hGup_def
    have hG_le : G ≤ Gup := by
      have hcoeff : (0:ℝ) ≤ 2 * u * (ξ - 1/2) := by
        apply mul_nonneg (by linarith [hu_pos.le])
        linarith
      have hT := mul_le_mul_of_nonneg_left hlog_high hcoeff
      rw [hGup_def]
      linarith [hG_le_base, hT]
    have hnum_le : (1 + Real.sqrt (1 + a)) * (1 + ξ) * a * G
        ≤ (2 + a/2) * (1 + ξ) * a * Gup := by
      have hs1 : (1 + Real.sqrt (1 + a)) * (1 + ξ) ≤ (2 + a/2) * (1 + ξ) :=
        mul_le_mul_of_nonneg_right hsqrt (by linarith)
      have hs2 : (1 + Real.sqrt (1 + a)) * (1 + ξ) * a ≤ (2 + a/2) * (1 + ξ) * a :=
        mul_le_mul_of_nonneg_right hs1 ha_pos.le
      have hnonneg : (0:ℝ) ≤ (2 + a/2) * (1 + ξ) * a := by positivity
      exact mul_le_mul hs2 hG_le hG_nonneg hnonneg
    have hpoly_div : (2 + a/2) * (1 + ξ) * a * Gup ≤ 9/64 * ((1 - a) * (1 + a * ξ)) := by
      have huGup_eq : u * Gup = u * (1 - ξ + ξ * u^2 - u)
          + 2 * u^2 * (ξ - 1/2) * (t + t^2/2 + t^3/3) + u * ((ξ - 1/2) * t^4 / 2) := by
        rw [hGup_def]
        field_simp [hu_pos.ne']
        ring
      have huGup_le : u * Gup ≤ u * (1 - ξ + ξ * u^2 - u)
          + 2 * u^2 * (ξ - 1/2) * (t + t^2/2 + t^3/3) + (ξ - 1/2) * t^4 / 2 := by
        rw [huGup_eq]
        have hterm : u * ((ξ - 1/2) * t^4 / 2) ≤ (ξ - 1/2) * t^4 / 2 :=
          mul_le_of_le_one_left (by positivity) hu1.le
        linarith
      have hle1 : (2 + a/2) * (1 + ξ) * a * Gup
          ≤ (2 + u^2/2) * (1 + ξ) * u * (u * (1 - ξ + ξ * u^2 - u)
            + 2 * u^2 * (ξ - 1/2) * (t + t^2/2 + t^3/3) + (ξ - 1/2) * t^4 / 2) := by
        have heq : (2 + a/2) * (1 + ξ) * a * Gup = (2 + u^2/2) * (1 + ξ) * u * (u * Gup) := by
          rw [← hu_sq]; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left huGup_le (by positivity)
      have hle2 : (2 + u^2/2) * (1 + ξ) * u * (u * (1 - ξ + ξ * u^2 - u)
            + 2 * u^2 * (ξ - 1/2) * (t + t^2/2 + t^3/3) + (ξ - 1/2) * t^4 / 2)
          ≤ 9/64 * ((1 - a) * (1 + a * ξ)) := by
        have heq2 : (2 + u^2/2) * (1 + ξ) * u * (u * (1 - ξ + ξ * u^2 - u)
              + 2 * u^2 * (ξ - 1/2) * (t + t^2/2 + t^3/3) + (ξ - 1/2) * t^4 / 2)
            = ((2 + u^2/2) * (1 + ξ) * u^2 * (u * (1 - ξ + ξ * u^2 - u)
              + 2 * u^2 * (ξ - 1/2) * (t + t^2/2 + t^3/3) + (ξ - 1/2) * t^4 / 2)) / u := by
          field_simp [hu_pos.ne']
        rw [heq2, div_le_iff₀ hu_pos]
        have hden2 : (1 - a) * (1 + a * ξ) = (1 - u^2) * (1 + u^2 * ξ) := by rw [← hu_sq]
        rw [hden2, ht_def]
        linarith [hpoly_high]
      exact le_trans hle1 hle2
    linarith [hnum_le, hpoly_div]
  · rw [not_le] at hcase
    set Gup := 1 - ξ + ξ * u^2 - u
      + 2 * u * (ξ - 1/2) * (t + t^2/2 + t^3/3) with hGup_def
    have hG_le : G ≤ Gup := by
      have hcoeff : 2 * u * (ξ - 1/2) ≤ (0:ℝ) := by
        apply mul_nonpos_of_nonneg_of_nonpos (by linarith [hu_pos.le])
        linarith
      have hT := mul_le_mul_of_nonpos_left hlog_low hcoeff
      rw [hGup_def]
      linarith [hG_le_base, hT]
    have hnum_le : (1 + Real.sqrt (1 + a)) * (1 + ξ) * a * G
        ≤ (2 + a/2) * (1 + ξ) * a * Gup := by
      have hs1 : (1 + Real.sqrt (1 + a)) * (1 + ξ) ≤ (2 + a/2) * (1 + ξ) :=
        mul_le_mul_of_nonneg_right hsqrt (by linarith)
      have hs2 : (1 + Real.sqrt (1 + a)) * (1 + ξ) * a ≤ (2 + a/2) * (1 + ξ) * a :=
        mul_le_mul_of_nonneg_right hs1 ha_pos.le
      have hnonneg : (0:ℝ) ≤ (2 + a/2) * (1 + ξ) * a := by positivity
      exact mul_le_mul hs2 hG_le hG_nonneg hnonneg
    have hpoly_div : (2 + a/2) * (1 + ξ) * a * Gup ≤ 9/64 * ((1 - a) * (1 + a * ξ)) := by
      have huGup_eq : u * Gup = u * (1 - ξ + ξ * u^2 - u)
          + 2 * u^2 * (ξ - 1/2) * (t + t^2/2 + t^3/3) := by
        rw [hGup_def]; ring
      have hle1 : (2 + a/2) * (1 + ξ) * a * Gup
          ≤ (2 + u^2/2) * (1 + ξ) * u * (u * (1 - ξ + ξ * u^2 - u)
            + 2 * u^2 * (ξ - 1/2) * (t + t^2/2 + t^3/3)) := by
        have heq : (2 + a/2) * (1 + ξ) * a * Gup = (2 + u^2/2) * (1 + ξ) * u * (u * Gup) := by
          rw [← hu_sq]; ring
        rw [heq, huGup_eq]
      have hle2 : (2 + u^2/2) * (1 + ξ) * u * (u * (1 - ξ + ξ * u^2 - u)
            + 2 * u^2 * (ξ - 1/2) * (t + t^2/2 + t^3/3))
          ≤ 9/64 * ((1 - a) * (1 + a * ξ)) := by
        have heq2 : (2 + u^2/2) * (1 + ξ) * u * (u * (1 - ξ + ξ * u^2 - u)
              + 2 * u^2 * (ξ - 1/2) * (t + t^2/2 + t^3/3))
            = ((2 + u^2/2) * (1 + ξ) * u^2 * (u * (1 - ξ + ξ * u^2 - u)
              + 2 * u^2 * (ξ - 1/2) * (t + t^2/2 + t^3/3))) / u := by
          field_simp [hu_pos.ne']
        rw [heq2, div_le_iff₀ hu_pos]
        have hden2 : (1 - a) * (1 + a * ξ) = (1 - u^2) * (1 + u^2 * ξ) := by rw [← hu_sq]
        rw [hden2, ht_def]
        linarith [hpoly_low]
      exact le_trans hle1 hle2
    linarith [hnum_le, hpoly_div]

