-- Prove2me | Theorems.hex_33.hex_18.Thm_Kyprianou_Ch07_Bridges_largeTimeSignIntegralFiniteMesh
-- name    : Kyprianou.Ch07.Bridges.largeTimeSignIntegralFiniteMesh
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:33:03.29817+00:00
-- url     : https://prove2.me/theorems/3318dcdd-dda2-5b09-8223-367bdaa6c488
-- title:
--   Finite reciprocal-time integral yields a mesh with finite harmonic series
-- statement:
--   Average harmonic sign series over mesh sizes in [a,2a]. The Chapter 6 kernel vanishes below a and is bounded by 4a/t for positive times, so the averaged series is finite under the large-time reciprocal integral hypothesis. Since the averaging interval has positive length, some mesh has finite series.
-- source:
--   Kyprianou (2006), Theorem 7.1; large-time mesh averaging.

import Theorems.hex_1d.hex_cb.Thm_Kyprianou_Ch06_spitzerMeshAveragingKernelBounds
import Theorems.hex_a3.hex_34.Thm_Kyprianou_Ch06_spitzerMeshAverageIdentity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.largeTimeSignIntegralFiniteMesh (f : Real → ENNReal) (hf : Measurable f) (a : Real) (ha : 1 < a)
    (hfin : (∫⁻ t in Set.Ioi (1:Real), ENNReal.ofReal (1/t)*f t) < ⊤) :
    ∃ h ∈ Set.Icc a (2*a), (∑' n : Nat,
      ENNReal.ofReal (1/(n+1:Real))*f ((n+1:Real)*h)) < ⊤ := by
  sorry
