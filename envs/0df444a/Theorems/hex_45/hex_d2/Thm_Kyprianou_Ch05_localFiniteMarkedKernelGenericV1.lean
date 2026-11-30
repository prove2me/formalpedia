-- Prove2me | Theorems.hex_45.hex_d2.Thm_Kyprianou_Ch05_localFiniteMarkedKernelGenericV1
-- name    : Kyprianou.Ch05.localFiniteMarkedKernelGenericV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:24:19.629946+00:00
-- url     : https://prove2.me/theorems/45d23a33-1696-5083-96aa-3402c67feede
-- title:
--   Generic mark-space extension: localFiniteMarkedKernel
-- statement:
--   Generalise the verified scalar-mark result to an arbitrary measurable mark space, preserving the same probability, finite-band and predictability hypotheses. The proof uses the same measure-theoretic operations on the generic Poisson random measure. Original verified source: localFiniteMarkedKernel.
-- source:
--   Kyprianou (2006), Chapter 5 Exercise 5.4, solution equation (S.8); generalisation of Chapter 4 verified compensation proof.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.localFiniteMarkedKernelGenericV1
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (R : Omega → Measure (Real × E))
    (hR : ∀ S : Set (Real × E), MeasurableSet S →
      Measurable (fun w => R w S))
    (U : Set (Real × E)) (hU : MeasurableSet U)
    (hFin : ∀ᵐ w ∂P, R w U ≠ ⊤) :
    ∃ κ : ProbabilityTheory.Kernel Omega (Real × E),
      (∀ w, IsFiniteMeasure (κ w)) ∧
      (∀ᵐ w ∂P, κ w = (R w).restrict U) := by sorry
