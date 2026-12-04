-- Prove2me | Theorems.hex_30.hex_c7.Thm_unitTimeLadderNormalisationDeterminesCharacteristicBoundaryV1
-- name    : unitTimeLadderNormalisationDeterminesCharacteristicBoundaryV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:51:48.517474+00:00
-- url     : https://prove2.me/theorems/30c7341e-c500-56a5-9af9-c855acc4740d
-- title:
--   Unit-time ladder normalization determines the characteristic Wiener–Hopf boundary
-- statement:
--   A Lévy process with actual ascending and descending admissible bivariate ladder exponents has the unscaled characteristic Wiener–Hopf product once the two logarithmic discount moments at local-time one multiply to one.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5(i)

import Mathlib
import Theorems.hex_93.hex_c1.Thm_Kyprianou_Ch06_wienerHopfFactorisationAllFourPartsV2
import Theorems.hex_8e.hex_b1.Thm_noncompoundExponentialClockExtensionPreservesLevyAndLocalTimesV1
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem unitTimeLadderNormalisationDeterminesCharacteristicBoundaryV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (Lup Ldown : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hNonCompound : ¬ IsCompoundPoissonProcess P X)
    (hLup : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hLdown : IsAdmissibleLocalTimeAtMaximum P F (fun s w => -X s w) Ldown)
    (psi : ℝ → ℂ) (kappa kappaHat : ℂ → ℂ → ℂ)
    (hPsi : ∀ (t : NNReal) (theta : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * psi theta))
    (hKappa : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime Lup r w
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kappa a b))
    (hKappaHat : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime Ldown r w
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum (fun s w => -X s w) (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kappaHat a b))
    (hHol : ∀ a : ℂ, 0 < a.re → DifferentiableOn ℂ (kappa a) {b : ℂ | 0 < b.re})
    (hHolHat : ∀ a : ℂ, 0 < a.re → DifferentiableOn ℂ (kappaHat a) {b : ℂ | 0 < b.re})
    (hCon : ContinuousOn (fun ab : ℂ × ℂ => kappa ab.1 ab.2) {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (hConHat : ContinuousOn (fun ab : ℂ × ℂ => kappaHat ab.1 ab.2) {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (hScale : Real.log (∫ w, let t := inverseLocalTime Lup 1 w
      if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0 : NNReal):ℝ)) ∂P) *
      Real.log (∫ w, let t := inverseLocalTime Ldown 1 w
      if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0 : NNReal):ℝ)) ∂P) = 1) :
    ∀ θ : ℝ, kappa 0 (-Complex.I*(θ:ℂ)) * kappaHat 0 (Complex.I*(θ:ℂ)) = psi θ := by sorry
