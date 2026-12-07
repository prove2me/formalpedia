-- Prove2me | Theorems.hex_1b.hex_cc.Thm_Kyprianou_Ch10_LampertiRepair_spliced_cylinder_compensated_identity_ae
-- name    : Kyprianou.Ch10.LampertiRepair.spliced_cylinder_compensated_identity_ae
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:02:40.510323+00:00
-- url     : https://prove2.me/theorems/1bccface-59f6-5c73-9b59-1b19ce5fe7ab
-- title:
--   The spliced compensated identity needs only an almost-sure early cylinder version
-- statement:
--   The early section is tested on its adapted version and the late section retains its elapsed copy history.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.spliced_cylinder_compensated_identity_ae {Ω ξ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ] [Nonempty ξ]
    (P : Measure Ω) (Q : Measure ξ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (D A : Set Ω) (C : Set (Ω × ξ)) (hD : MeasurableSet D)
    (hA : MeasurableSet A) (hC : MeasurableSet C)
    (hBeforeCylinder : ∀ᵐ w ∂P, ∀ z : ξ, ((w,z) ∈ C ∧ w ∈ D) ↔ w ∈ A)
    (M N : Ω × ξ → ℝ) (hM : Integrable M (P.prod Q)) (hN : Integrable N (P.prod Q))
    (S R : Ω → ℝ)
    (hMmean : ∀ᵐ w ∂(P.restrict A), (∫ z, M (w,z) ∂Q) = S w)
    (hNmean : ∀ᵐ w ∂(P.restrict A), (∫ z, N (w,z) ∂Q) = R w)
    (hEarly : (∫ w in A, S w ∂P) = ∫ w in A, R w ∂P)
    (hLate : ∀ᵐ w ∂(P.restrict Dᶜ),
      (∫ z in {z | (w,z) ∈ C}, M (w,z) ∂Q) =
        ∫ z in {z | (w,z) ∈ C}, N (w,z) ∂Q) :
    (∫ p in C, M p ∂(P.prod Q)) = ∫ p in C, N p ∂(P.prod Q) := by sorry
