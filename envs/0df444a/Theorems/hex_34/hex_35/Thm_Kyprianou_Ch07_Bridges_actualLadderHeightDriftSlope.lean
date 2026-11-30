-- Prove2me | Theorems.hex_34.hex_35.Thm_Kyprianou_Ch07_Bridges_actualLadderHeightDriftSlope
-- name    : Kyprianou.Ch07.Bridges.actualLadderHeightDriftSlope
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:07:31.970053+00:00
-- url     : https://prove2.me/theorems/3435dacd-fc38-4f28-98d3-2430db6e2f6b
-- title:
--   Identify the actual ladder-height exponent slope with its killed Laplace triplet drift
-- statement:
--   Apply the actual killed height complex transform to the real ray. Equality of the two killed real Laplace transforms at unit time identifies the two exponents by injectivity of the real exponential. The Chapter 5 killed-Laplace slope theorem then identifies the limiting slope and its positivity with the spatial drift. The genuine killed real transform remains an explicit premise, not an assumed ladder-process construction.
-- source:
--   Kyprianou (2006), Chapter 7, adapting proved Chapter 5 and 6 results.

import Theorems.hex_a8.hex_6a.Thm_Kyprianou_Ch06_actualKilledHeightComplexLawRealRay
import Theorems.hex_91.hex_1d.Thm_Kyprianou_Ch05_killedLaplaceExponentSlopeLimitV1
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.actualLadderHeightDriftSlope {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (kappa : Complex → Complex → Complex)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hT : Kyprianou.Ch05.IsKilledLaplaceTriplet eta d Pi Phi)
    (hKappa : ∀ (a b : Complex), 0 ≤ a.re → 0 ≤ b.re → ∀ t : NNReal,
      (∫ w, let tau := Kyprianou.Ch06.inverseLocalTime L t w
        if tau = ⊤ then (0 : Complex) else Complex.exp
          (-a * (↑((tau.untopD 0 : NNReal) : Real) : Complex) -
            b * (↑(Kyprianou.Ch06.runningMaximum X (tau.untopD 0) w) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) * kappa a b))
    (hReal : ∀ (t : NNReal) (q : Real), 0 ≤ q →
      (∫ w, let tau := Kyprianou.Ch06.inverseLocalTime L t w
        if tau = ⊤ then (0 : Real) else Real.exp
          (-q * Kyprianou.Ch06.runningMaximum X (tau.untopD 0) w) ∂P) =
        Real.exp (-(t : Real) * Phi q)) :
    (∀ q : Real, 0 ≤ q → (kappa 0 (q : Complex)).re = Phi q) ∧
    Tendsto (fun q : Real => (kappa 0 (q : Complex)).re / q) atTop (nhds d) ∧
    ((∃ a : Real, 0 < a ∧
      Tendsto (fun q : Real => (kappa 0 (q : Complex)).re / q) atTop (nhds a)) ↔
      0 < d) := by
  sorry
