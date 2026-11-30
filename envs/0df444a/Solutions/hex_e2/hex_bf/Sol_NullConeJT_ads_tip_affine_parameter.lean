-- Prove2me | solution 1 for NullConeJT.ads_tip_affine_parameter
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T05:21:36.421256+00:00
-- url     : https://prove2.me/submissions/a235705a-d958-4406-99dc-040de8816eca

import Theorems.hex_fe.hex_80.Thm_NullConeJT_ads_coordinate_geodesic_acceleration
import Theorems.hex_ec.hex_40.Thm_NullConeJT_ads_proper_distance
import Definitions.hex_4a.hex_f2.Def_NullConeJTClockGeometry
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open NullConeJT

theorem solution (L σS : ℝ) (radius : 0 < L) (cornerPos : 0 < σS)
    (cornerDomain : σS < Real.pi / 2) :
    (∀ τ σ, |σ| < Real.pi / 2 →
      sigmaOfAffine L (tipAffine L σ) = σ ∧
      tipAffine L σ = L * Real.sinh (properDistance L τ σ / L)) ∧
    (∀ τ u, |sigmaOfAffine L u| < Real.pi / 2 ∧ tipAffine L (sigmaOfAffine L u) = u ∧
      distanceInAffine L τ u = L * Real.arsinh (u / L) ∧
      HasDerivAt (distanceInAffine L τ) (Real.cosh (distanceInAffine L τ u / L))⁻¹ u) ∧
    (tipAffine L 0 = 0 ∧ ∀ τ, HasDerivAt (distanceInAffine L τ) 1 0) ∧
    (∀ u,
      let ray := fun t => (sigmaOfAffine L t - σS, sigmaOfAffine L t)
      let speed := fun t => L / (L ^ 2 + t ^ 2)
      let velocity := fun t => (speed t, speed t)
      let a := -(2 * L * u) / (L ^ 2 + u ^ 2) ^ 2
      HasDerivAt ray (velocity u) u ∧ HasDerivAt velocity (a, a) u ∧
        (a, a) + adsClockConnectionAcceleration L (sigmaOfAffine L u) (velocity u) = (0, 0)) := by
  have proper := NullConeJT.ads_proper_distance L σS radius cornerPos cornerDomain
  have inStrip (u : ℝ) : |sigmaOfAffine L u| < Real.pi / 2 :=
    abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have leftInverse (s : ℝ) (hs : |s| < Real.pi / 2) :
      sigmaOfAffine L (tipAffine L s) = s := by
    rw [sigmaOfAffine, tipAffine, mul_div_cancel_left₀ _ radius.ne']
    exact Real.arctan_tan (abs_lt.mp hs).1 (abs_lt.mp hs).2
  have rightInverse (u : ℝ) : tipAffine L (sigmaOfAffine L u) = u := by
    rw [tipAffine, sigmaOfAffine, Real.tan_arctan]
    field_simp [radius.ne']
  have distanceEq (τ u : ℝ) : distanceInAffine L τ u = L * Real.arsinh (u / L) := by
    rw [distanceInAffine, ((proper τ).1 _ (inStrip u)).2.2.1,
      sigmaOfAffine, Real.tan_arctan]
  have ratio (u : ℝ) : HasDerivAt (fun t => t / L) L⁻¹ u := by
    simpa using (hasDerivAt_id u).div_const L
  have distanceDerivative (τ u : ℝ) :
      HasDerivAt (distanceInAffine L τ) (Real.cosh (distanceInAffine L τ u / L))⁻¹ u := by
    have equality : distanceInAffine L τ = fun t => L * Real.arsinh (t / L) :=
      funext (distanceEq τ)
    have h := ((Real.hasDerivAt_arsinh (u / L)).comp u (ratio u)).const_mul L
    have coeff : L * ((Real.sqrt (1 + (u / L) ^ 2))⁻¹ * L⁻¹) =
        (Real.sqrt (1 + (u / L) ^ 2))⁻¹ := by
      rw [← mul_assoc, mul_comm L, mul_assoc, mul_inv_cancel₀ radius.ne', mul_one]
    rw [coeff] at h
    rw [distanceEq, mul_div_cancel_left₀ _ radius.ne', Real.cosh_arsinh, equality]
    exact h
  refine ⟨?_, fun τ u => ⟨inStrip u, rightInverse u, distanceEq τ u, distanceDerivative τ u⟩, ?_, ?_⟩
  · intro τ s hs
    refine ⟨leftInverse s hs, ?_⟩
    rw [((proper τ).1 s hs).2.2.1, mul_div_cancel_left₀ _ radius.ne', Real.sinh_arsinh, tipAffine]
  · refine ⟨by simp [tipAffine], ?_⟩
    intro τ
    simpa [distanceEq τ 0] using distanceDerivative τ 0
  · intro u
    let speed : ℝ → ℝ := fun t => L / (L ^ 2 + t ^ 2)
    let a : ℝ := -(2 * L * u) / (L ^ 2 + u ^ 2) ^ 2
    have positiveDenom : 0 < L ^ 2 + u ^ 2 := by positivity
    have normalizedDenom : 0 < 1 + (u / L) ^ 2 := by positivity
    have dsigma : HasDerivAt (sigmaOfAffine L) (speed u) u := by
      have coeff : (1 / (1 + (u / L) ^ 2)) * L⁻¹ = speed u := by
        dsimp [speed]
        field_simp [radius.ne', positiveDenom.ne', normalizedDenom.ne']
      exact ((Real.hasDerivAt_arctan (u / L)).comp u (ratio u)).congr_deriv coeff
    have dspeed : HasDerivAt speed a u := by
      have hdenom : HasDerivAt (fun t => L ^ 2 + t ^ 2) (2 * u) u := by
        simpa using (((hasDerivAt_id u).pow 2).const_add (L ^ 2))
      have h := (hasDerivAt_const u L).div hdenom positiveDenom.ne'
      have speedForm : speed = (fun _ => L) / (fun t => L ^ 2 + t ^ 2) := rfl
      rw [speedForm]
      have coeff : (0 * (L ^ 2 + u ^ 2) - L * (2 * u)) / (L ^ 2 + u ^ 2) ^ 2 = a := by
        dsimp [a]
        ring
      exact h.congr_deriv coeff
    let geo := adsClockConnectionAcceleration L (sigmaOfAffine L u) (speed u, speed u)
    have formula := (NullConeJT.ads_coordinate_geodesic_acceleration L σS radius cornerPos
      cornerDomain (sigmaOfAffine L u) (inStrip u)).1 ![speed u, speed u]
    have timeComponent : geo.1 =
        2 * Real.tan (sigmaOfAffine L u) * speed u * speed u := formula.1
    have spaceComponent : geo.2 =
        Real.tan (sigmaOfAffine L u) * (speed u ^ 2 + speed u ^ 2) := formula.2
    have cancel : a + 2 * (u / L) * speed u ^ 2 = 0 := by
      dsimp [a, speed]
      field_simp [radius.ne', positiveDenom.ne']
      <;> ring
    refine ⟨(dsigma.sub_const σS).prodMk dsigma, dspeed.prodMk dspeed, ?_⟩
    change (a, a) + geo = (0, 0)
    apply Prod.ext
    · change a + geo.1 = 0
      rw [timeComponent, sigmaOfAffine, Real.tan_arctan]
      simpa [pow_two, mul_assoc] using cancel
    · change a + geo.2 = 0
      rw [spaceComponent, sigmaOfAffine, Real.tan_arctan]
      linear_combination cancel
