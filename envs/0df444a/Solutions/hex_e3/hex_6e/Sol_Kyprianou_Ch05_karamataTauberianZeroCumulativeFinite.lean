-- Prove2me | solution 1 for Kyprianou.Ch05.karamataTauberianZeroCumulativeFinite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:22:56.932797+00:00
-- url     : https://prove2.me/submissions/02a45117-982f-433c-afe6-b3d0b365e50b

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
import Theorems.hex_11.hex_77.Thm_Kyprianou_Ch05_karamataZeroForwardFinite
import Theorems.hex_a6.hex_cf.Thm_Kyprianou_Ch05_karamataZeroReverseFinite
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
open Kyprianou.Ch05 Set

theorem solution
    (U : Measure Real) (L : Real → Real) (rho : Real)
    (hL : SlowlyVaryingAtZero L) (hRho : 0 ≤ rho)
    (hSupport : U (Iio (0 : Real)) = 0)
    (hFinite : ∀ t : Real, 0 < t → positiveLaplace U t ≠ ⊤) :
    (Tendsto (fun theta : Real => (positiveLaplace U theta).toReal /
      (theta^(-rho)*L (1/theta))) atTop (nhds 1)) ↔
    (Tendsto (fun x : Real => (cumulativePotential U x).toReal /
      (x^rho*L x/Real.Gamma (1+rho))) (nhdsWithin (0 : Real) (Ioi 0)) (nhds 1)) := by
  exact ⟨karamataZeroForwardFinite U L rho hL hRho hSupport hFinite,
    karamataZeroReverseFinite U L rho hL hRho hSupport hFinite⟩
