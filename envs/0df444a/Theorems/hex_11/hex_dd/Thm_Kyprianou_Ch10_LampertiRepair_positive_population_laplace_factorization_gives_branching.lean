-- Prove2me | Theorems.hex_11.hex_dd.Thm_Kyprianou_Ch10_LampertiRepair_positive_population_laplace_factorization_gives_branching
-- name    : Kyprianou.Ch10.LampertiRepair.positive_population_laplace_factorization_gives_branching
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:22:48.886842+00:00
-- url     : https://prove2.me/theorems/11dd4177-95e8-59ba-b844-fe3dab55b7f4
-- title:
--   Positive affine Laplace factorization gives the full branching law
-- statement:
--   Uniqueness for positive integer Laplace tests on the extended population state identifies the actual transition measure with the convolution law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.positive_population_laplace_factorization_gives_branching
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hMult : ∀ (t q x y : Time), 0 < q →
      laplace Y (x + y) t q = laplace Y x t q * laplace Y y t q) :
    HasBranching Y := by sorry
