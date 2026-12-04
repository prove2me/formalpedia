-- Prove2me | Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1
-- name    : realLevyTripletReflectedV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:42:54.861588+00:00
-- url     : https://prove2.me/theorems/0ff60687-9b4e-5fe4-9584-9eca0bb7499f
-- title:
--   Reflection of a real Levy triplet and its one-sided tails
-- statement:
--   Negating the real Lévy process preserves its Gaussian variance, negates its drift and pushes its Lévy measure through negation. The reflected left tail at minus a equals the original right tail at a.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.16; reflecting the original Lévy triplet

import Mathlib
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem realLevyTripletReflectedV1
    {W : Type} [MeasurableSpace W] (P : Measure W)
    (X : NNReal → W → Real) (b : Real) (s : NNReal) (nu : Measure Real)
    (h : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b s nu) :
    Kyprianou.Ch06.IsLevyKhintchineTriplet P (fun t w => -X t w) (-b) s
      (nu.map fun z : Real => -z) ∧
    ∀ a : Real, (nu.map fun z : Real => -z) (Iio (-a)) = nu (Ioi a) := by sorry
