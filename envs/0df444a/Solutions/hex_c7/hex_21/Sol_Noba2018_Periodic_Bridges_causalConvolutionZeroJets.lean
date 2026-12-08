-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.causalConvolutionZeroJets
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:47:10.270858+00:00
-- url     : https://prove2.me/submissions/e68665fd-a0f7-40fd-a8ff-47d2c75a0847

import Theorems.hex_2e.hex_e2.Thm_Noba2018_Periodic_Bridges_zeroLeftDerivOfVanishingSlopeBound
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.NormNum
open Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (C U A : ℝ → ℝ) (M : ℝ)
    (hC : ∀ t ≤ 0, C t = 0)
    (hU : Tendsto U (𝓝[>] (0:ℝ)) (𝓝 0))
    (hV : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), |C t| ≤ t*(M*U t))
    (hD : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), |deriv C t| ≤ t*(M*A t)) :
    HasDerivAt C 0 0 ∧
    (Tendsto A (𝓝[>] (0:ℝ)) (𝓝 0) → HasDerivAt (deriv C) 0 0) := by
  have hU' : Tendsto (fun t => M*U t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using hU.const_mul M
  have h0 := Noba2018.Periodic.Bridges.zeroLeftDerivOfVanishingSlopeBound C (fun t => M*U t)
    hC hU' hV
  refine ⟨h0,?_⟩
  intro hA
  have hD0 (t : ℝ) (ht : t ≤ 0) : deriv C t = 0 := by
    rcases ht.lt_or_eq with h|h
    · have hJ : HasDerivAt C 0 t := by
        apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds h] with z hz
        exact hC z (show z < 0 from hz).le
      exact hJ.deriv
    · simpa only [h] using h0.deriv
  have hz : Tendsto (fun t => M*A t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using hA.const_mul M
  have h2 := Noba2018.Periodic.Bridges.zeroLeftDerivOfVanishingSlopeBound (deriv C)
    (fun t => M*A t) hD0 hz hD
  exact h2
