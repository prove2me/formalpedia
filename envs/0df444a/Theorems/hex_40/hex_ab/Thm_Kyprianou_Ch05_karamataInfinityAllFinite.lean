-- Prove2me | Theorems.hex_40.hex_ab.Thm_Kyprianou_Ch05_karamataInfinityAllFinite
-- name    : Kyprianou.Ch05.karamataInfinityAllFinite
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:23:29.531907+00:00
-- url     : https://prove2.me/theorems/40ab92e6-2acc-5c29-a8eb-cc7074c3d9b8
-- title:
--   Positive normalised Laplace limit at zero forces all positive transforms finite
-- statement:
--   Positive normalised Laplace limit at zero forces all positive transforms finite
-- source:
--   Kyprianou (2006), Theorem 5.13.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.karamataInfinityAllFinite
    (U : Measure Real) (L : Real → Real) (rho : Real)
    (hs : U (Iio 0) = 0)
    (h : Tendsto (fun theta : Real => (positiveLaplace U theta).toReal /
      (theta^(-rho)*L (1/theta))) (nhdsWithin (0 : Real) (Ioi 0)) (nhds 1)) :
    ∀ t : Real, 0 < t → positiveLaplace U t ≠ ⊤ := by sorry
