-- Prove2me | Theorems.hex_23.hex_c1.Thm_Kyprianou_Ch06_stableLaplaceLawNoPositiveLevyMass
-- name    : Kyprianou.Ch06.stableLaplaceLawNoPositiveLevyMass
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T09:18:01.442627+00:00
-- url     : https://prove2.me/theorems/23c1bf77-54de-5330-b580-d800fd69835c
-- title:
--   Stable positive Laplace law forces spectrally negative Lévy measure
-- statement:
--   The Lévy measure of a process with the stated stable Laplace transform is concentrated on strictly negative jumps; use small-time positive tests and Lévy triplet recovery.
-- source:
--   Kyprianou (2006), Chapter 6 stable supremum exercise; small-time Lévy-measure test.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem stableLaplaceLawNoPositiveLevyMass
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (alpha : ℝ) (ha : 0 < alpha)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ (t : NNReal) (lambda : ℝ), 0 ≤ lambda →
      (∫ w, Real.exp (lambda * X t w) ∂P) =
        Real.exp ((t : ℝ) * lambda ^ alpha))
    (b : ℝ) (sigma2 : NNReal) (nu : Measure ℝ)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu) :
    nu (Ici (0 : ℝ)) = 0 := by
  sorry
end Kyprianou.Ch06
