-- Prove2me | Theorems.hex_11.hex_77.Thm_Kyprianou_Ch05_karamataZeroForwardFinite
-- name    : Kyprianou.Ch05.karamataZeroForwardFinite
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:15:34.854097+00:00
-- url     : https://prove2.me/theorems/11778400-f8b1-48cd-ab7f-0c54aeef7ea7
-- title:
--   Karamata Tauberian implication at zero with finite transforms
-- statement:
--   Karamata Tauberian implication at zero with finite transforms
-- source:
--   Kyprianou (2006), Theorems 5.13 and 5.14, Corollary 5.15.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.karamataZeroForwardFinite
    (U : Measure Real) (L : Real → Real) (rho : Real)
    (hL : SlowlyVaryingAtZero L) (hRho : 0 ≤ rho)
    (hSupport : U (Iio 0) = 0)
    (hFinite : ∀ t : Real, 0 < t → positiveLaplace U t ≠ ⊤) :
    Tendsto (fun theta : Real => (positiveLaplace U theta).toReal / (theta ^ (-rho) * L (1 / theta))) atTop (nhds 1) →
    Tendsto (fun x : Real => (cumulativePotential U x).toReal / (x ^ rho * L x / Real.Gamma (1 + rho))) (nhdsWithin (0 : Real) (Ioi 0)) (nhds 1) := by sorry
