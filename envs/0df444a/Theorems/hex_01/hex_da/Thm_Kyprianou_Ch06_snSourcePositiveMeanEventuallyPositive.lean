-- Prove2me | Theorems.hex_01.hex_da.Thm_Kyprianou_Ch06_snSourcePositiveMeanEventuallyPositive
-- name    : Kyprianou.Ch06.snSourcePositiveMeanEventuallyPositive
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:07:24.72888+00:00
-- url     : https://prove2.me/theorems/01da18dd-a450-5c89-ae23-94a4b52f7763
-- title:
--   Positive-mean spectrally negative source eventually becomes strictly positive
-- statement:
--   A finite positive mean spectrally negative Levy source is almost surely strictly positive at all sufficiently large times, without requiring completeness of the underlying probability space.
-- source:
--   Kyprianou (2006), Exercise 6.5, Chapter 4 infimum classification and the strong law.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem snSourcePositiveMeanEventuallyPositive {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ)
    (b mu : ℝ) (sigma2 : NNReal) (nu : Measure ℝ)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hNoPositiveJumps : nu (Ioi 0) = 0)
    (hMean : Integrable (X 1) P ∧ (∫ w, X 1 w ∂P) = mu ∧ 0 < mu) :
    ∀ᵐ w ∂P, ∃ a : NNReal, ∀ t > a, 0 < X t w := by
  sorry
end Kyprianou.Ch06
