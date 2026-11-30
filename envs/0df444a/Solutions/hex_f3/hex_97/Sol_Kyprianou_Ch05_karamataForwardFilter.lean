-- Prove2me | solution 1 for Kyprianou.Ch05.karamataForwardFilter
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:26:52.848892+00:00
-- url     : https://prove2.me/submissions/5d6faa7a-de83-490d-933f-fa010626e1af

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Theorems.hex_4b.hex_11.Thm_Kyprianou_Ch05_karamataCumulativeFromLaplaceRatios
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
/-- Rescale the Laplace transform and apply the compact moment theorem. -/
theorem solution
    (U : Measure Real) (L : Real → Real) (rho : Real)
    (l l' : Filter Real) (hrho : 0 ≤ rho)
    (hs : U (Iio 0) = 0)
    (hfin : ∀ t : Real, 0 < t → positiveLaplace U t ≠ ⊤)
    (he : ∀ᶠ x in l, 0 < x)
    (hL : ∀ x : Real, 0 < x → 0 < L x)
    (hscale : ∀ t : Real, 0 < t → Tendsto (fun x : Real => t/x) l l')
    (hslow : ∀ t : Real, 0 < t → Tendsto (fun x : Real => L (t*x)/L x) l (nhds 1))
    (h : Tendsto (fun theta : Real => (positiveLaplace U theta).toReal /
      (theta^(-rho)*L (1/theta))) l' (nhds 1)) :
    Tendsto (fun x : Real => (cumulativePotential U x).toReal /
      (x^rho*L x/Real.Gamma (1+rho))) l (nhds 1) := by
  let c : Real → Real := fun x => (x^rho * L x)⁻¹
  have hc : ∀ᶠ x in l, 0 < x ∧ 0 ≤ c x := by
    filter_upwards [he] with x hx
    exact ⟨hx, inv_nonneg.mpr (mul_nonneg (Real.rpow_nonneg hx.le _) (hL x hx).le)⟩
  have hr (t : Real) (ht : 0 < t) :
      Tendsto (fun x => c x * (positiveLaplace U (t/x)).toReal) l
        (nhds (t^(-rho))) := by
    have hh := ((h.comp (hscale t ht)).mul (hslow t⁻¹ (inv_pos.mpr ht))).mul_const
      (t^(-rho))
    simp only [one_mul] at hh
    apply hh.congr'
    filter_upwards [he] with x hx
    change (positiveLaplace U (t/x)).toReal /
      ((t/x)^(-rho)*L (1/(t/x))) * (L (t⁻¹*x)/L x) * t^(-rho) = _
    rw [show 1/(t/x) = t⁻¹*x by field_simp, Real.div_rpow ht.le hx.le,
      Real.rpow_neg hx.le]
    have h1 := (hL x hx).ne'
    have h2 := (hL (t⁻¹*x) (mul_pos (inv_pos.mpr ht) hx)).ne'
    have h3 := (Real.rpow_pos_of_pos hx rho).ne'
    have h4 := (Real.rpow_pos_of_pos ht (-rho)).ne'
    dsimp [c]
    field_simp
    exact mul_div_cancel_right₀ _ (hL (x/t) (div_pos hx ht)).ne'
  have hb := (karamataCumulativeFromLaplaceRatios U c rho l hrho hs hfin hc hr).mul_const
    (Real.Gamma (1+rho))
  have hg : Real.Gamma (1+rho) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [one_div_mul_cancel hg] at hb
  apply hb.congr'
  filter_upwards [he] with x hx
  simp only [c, cumulativePotential]
  field_simp [(Real.rpow_pos_of_pos hx rho).ne', (hL x hx).ne']
  <;> ring
