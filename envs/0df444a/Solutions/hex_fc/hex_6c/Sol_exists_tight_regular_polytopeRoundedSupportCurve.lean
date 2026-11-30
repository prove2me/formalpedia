-- Prove2me | solution 1 for exists_tight_regular_polytopeRoundedSupportCurve
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:26:20.515534+00:00
-- url     : https://prove2.me/submissions/94d75b95-cbbd-48ba-8603-f383610fe828

import Definitions.hex_33.hex_0a.Def_Operator_Crouzeix_SmoothSupportEnvelopeApproximation
import Definitions.hex_ec.hex_3e.Def_Operator_Crouzeix_SmoothSupportCurve
import Definitions.hex_6d.hex_82.Def_Operator_Crouzeix_SmoothSupportEnvelopeTight
import Theorems.hex_ee.hex_01.Thm_exists_tight_polytopeRoundedSupportEnvelope
import Theorems.hex_5d.hex_12.Thm_contDiff_polytopeRoundedSupportCurve
import Theorems.hex_e5.hex_21.Thm_periodic_polytopeRoundedSupportCurve
import Theorems.hex_80.hex_2f.Thm_polytopeRoundedSupportCurve_regular


set_option autoImplicit false
open Complex Metric Set
open scoped ContDiff
theorem _root_.solution
    {u : Finset ℂ} (hu : u.Nonempty) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta rho : ℝ,
      0 < delta ∧ 0 < rho ∧
      convexHull ℝ (u : Set ℂ) ⊆
        smoothSupportOpenEnvelope
          (polytopeRoundedSupport u delta rho) ∧
      closure
          (smoothSupportOpenEnvelope
            (polytopeRoundedSupport u delta rho)) ⊆
        Metric.thickening epsilon (convexHull ℝ (u : Set ℂ)) ∧
      Function.Periodic (polytopeRoundedSupportCurve u delta rho)
        (2 * Real.pi) ∧
      ContDiff ℝ ∞ (polytopeRoundedSupportCurve u delta rho) ∧
      ∀ theta, deriv (polytopeRoundedSupportCurve u delta rho) theta ≠ 0 := by
  obtain ⟨delta, rho, hdelta, hrho, hin, hout⟩ :=
    exists_tight_polytopeRoundedSupportEnvelope hu hepsilon
  exact ⟨delta, rho, hdelta, hrho, hin, hout,
    periodic_polytopeRoundedSupportCurve u delta rho,
    contDiff_polytopeRoundedSupportCurve hu delta rho,
    polytopeRoundedSupportCurve_regular hu hdelta hrho⟩
