-- Prove2me | Theorems.hex_3f.hex_36.Thm_Kyprianou_Ch06_snSourcePositiveMeanInfimumLimit
-- name    : Kyprianou.Ch06.snSourcePositiveMeanInfimumLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:27:48.007121+00:00
-- url     : https://prove2.me/theorems/3f3698cc-e036-57a5-ba32-50c83c61b16e
-- title:
--   Integrated-tail infimum transform for the original Chapter 6 process
-- statement:
--   For a spectrally negative Chapter 6 real Lévy process with positive finite mean, its finite-horizon negative running maximum Laplace transform converges to the mean-normalised reciprocal of the integrated-tail exponent.
-- source:
--   Kyprianou (2006), Exercise 6.5, source law adapter to Chapter 4.

import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Topology.Order.Basic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem snSourcePositiveMeanInfimumLimit {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ)
    (b mu : ℝ) (sigma2 : NNReal) (nu : Measure ℝ)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hNoPositiveJumps : nu (Ioi 0) = 0)
    (hMean : Integrable (X 1) P ∧ (∫ w, X 1 w ∂P) = mu ∧ 0 < mu) :
    ∀ q : ℝ, 0 < q →
      Tendsto (fun t : NNReal => ∫ w,
        Real.exp (-q*runningMaximum (fun u w => -X u w) t w) ∂P)
        atTop (nhds (mu/(mu+q*(sigma2:ℝ)/2+
          ∫ t in Ioi (0:ℝ), (1-Real.exp (-q*t))*(nu (Iio (-t))).toReal))) := by
  sorry
end Kyprianou.Ch06
