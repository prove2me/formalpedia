-- Prove2me | Theorems.hex_43.hex_f0.Thm_Kyprianou_Ch07_Bridges_commonRepresentativeWithTriplet
-- name    : Kyprianou.Ch07.Bridges.commonRepresentativeWithTriplet
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:04:30.522468+00:00
-- url     : https://prove2.me/theorems/43f0ad1e-1c4e-5e4c-ab17-232219a79d15
-- title:
--   Common path representative with the original Lévy triplet
-- statement:
--   Combine the proved common-path representative and triplet conversion. Almost-sure equality at every fixed time transfers the marginal characteristic law to the same representative. The triplet is unchanged and the common null set permits later transfer of pathwise events.
-- source:
--   Kyprianou (2006), Chapters 3, 5, 6 and 7; shared reuse adapter.

import Theorems.hex_07.hex_b3.Thm_Kyprianou_Ch06_Bridges_realLevyProcessToLeanLevyAEV1
import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.commonRepresentativeWithTriplet {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (b : Real) (v : NNReal) (nu : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hT : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b v nu) :
    ∃ Y : NNReal → Omega → Real, ∃ T : ProbabilityTheory.LevyKhintchineTriple,
      ProbabilityTheory.IsLevyProcess Y P ∧ (∀ t, Measurable (Y t)) ∧
      (∀ᵐ w ∂P, ∀ t, Y t w = X t w) ∧
      T.drift = b ∧ T.gaussianVariance = v ∧ T.levyMeasure = nu ∧
      (∀ (t : NNReal) (xi : Real), charFun (P.map (Y t)) xi =
        Complex.exp (((t : Real) : Complex) * Kyprianou.Ch01.levyTripleExponent T xi)) := by
  sorry
