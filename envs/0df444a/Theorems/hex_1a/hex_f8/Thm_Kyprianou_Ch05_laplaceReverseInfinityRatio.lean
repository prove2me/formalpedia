-- Prove2me | Theorems.hex_1a.hex_f8.Thm_Kyprianou_Ch05_laplaceReverseInfinityRatio
-- name    : Kyprianou.Ch05.laplaceReverseInfinityRatio
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:21:12.01521+00:00
-- url     : https://prove2.me/theorems/1af87d9c-f017-5398-b206-71f6350ff1d8
-- title:
--   Cumulative ratio regular variation implies the normalised Laplace ratio limit
-- statement:
--   Cumulative ratio regular variation implies the normalised Laplace ratio limit
-- source:
--   Kyprianou (2006), Theorem 5.13, Abelian direction.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.laplaceReverseInfinityRatio
    (U : Measure Real) (rho : Real) (hrho : 0 ≤ rho)
    (hs : U (Iio 0) = 0) (hf : ∀ a : Real, U (Icc 0 a) < ⊤)
    (hpos : ∀ᶠ x : Real in atTop, 0 < (U (Icc 0 x)).toReal)
    (hRatio : ∀ y : Real, 0 < y →
      Tendsto (fun x => (U (Icc 0 (x*y))).toReal/(U (Icc 0 x)).toReal)
        atTop (nhds (y^rho))) :
    Tendsto (fun x : Real => (positiveLaplace U (1/x)).toReal/(U (Icc 0 x)).toReal)
      atTop (nhds (Real.Gamma (1+rho))) := by sorry
