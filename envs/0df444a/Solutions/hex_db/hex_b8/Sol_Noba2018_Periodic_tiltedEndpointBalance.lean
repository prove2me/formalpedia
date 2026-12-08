-- Prove2me | solution 1 for Noba2018.Periodic.tiltedEndpointBalance
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:24:20.590898+00:00
-- url     : https://prove2.me/submissions/df902676-b030-4f4e-8888-db57cbfad415

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open MeasureTheory Set
noncomputable section
set_option autoImplicit false

/-- Finite-interval integration by parts down to the possibly singular origin
of a nondecreasing scale. No finite right derivative at zero is needed. -/
theorem solution (W D : ℝ → ℝ) (θ b : ℝ) (hb : 0 ≤ b)
    (hW : ContinuousOn W (Ici 0)) (hD : ∀ u > 0, HasDerivAt W (D u) u)
    (hDpos : ∀ u > 0, 0 ≤ D u) :
    IntervalIntegrable D volume 0 b ∧
    W 0+(∫ u in (0 : ℝ)..b, Real.exp (-θ*u)*D u) =
    Real.exp (-θ*b)*W b+θ*(∫ u in (0 : ℝ)..b, Real.exp (-θ*u)*W u) := by
  let E (u : ℝ) := Real.exp (-θ*u)
  have hc : Continuous E := by unfold E; fun_prop
  have hwc : ContinuousOn W (uIcc (0 : ℝ) b) := by
    rw [uIcc_of_le hb]
    exact hW.mono Icc_subset_Ici_self
  have hd (u : ℝ) (hu : u ∈ Ioo (min 0 b) (max 0 b)) : HasDerivAt W (D u) u := by
    rw [min_eq_left hb,max_eq_right hb] at hu
    exact hD u hu.1
  have hp (u : ℝ) (hu : u ∈ Ioo (min 0 b) (max 0 b)) : 0 ≤ D u := by
    rw [min_eq_left hb,max_eq_right hb] at hu
    exact hDpos u hu.1
  have hi := intervalIntegral.intervalIntegrable_deriv_of_nonneg hwc hd hp
  have hed (u : ℝ) : HasDerivAt E (-θ*E u) u := by
    simpa [E,mul_comm] using (((hasDerivAt_id u).const_mul (-θ)).exp)
  have hec : Continuous (fun u => (-θ)*E u) := continuous_const.mul hc
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hc.continuousOn hwc
    (fun u _ => hed u) hd (hec.intervalIntegrable 0 b) hi
  change (∫ u in (0 : ℝ)..b, E u*D u) = E b*W b-E 0*W 0-
    ∫ u in (0 : ℝ)..b, (-θ*E u)*W u at H
  simp_rw [mul_assoc,intervalIntegral.integral_const_mul] at H
  have hE0 : E 0 = 1 := by simp [E]
  rw [hE0,one_mul] at H
  refine ⟨hi,?_⟩
  change W 0+(∫ u in (0 : ℝ)..b, E u*D u) =
    E b*W b+θ*(∫ u in (0 : ℝ)..b, E u*W u)
  rw [H]
  ring

#print axioms solution
