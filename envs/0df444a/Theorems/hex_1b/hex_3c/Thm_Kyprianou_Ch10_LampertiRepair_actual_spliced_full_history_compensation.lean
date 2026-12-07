-- Prove2me | Theorems.hex_1b.hex_3c.Thm_Kyprianou_Ch10_LampertiRepair_actual_spliced_full_history_compensation
-- name    : Kyprianou.Ch10.LampertiRepair.actual_spliced_full_history_compensation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:28:20.222494+00:00
-- url     : https://prove2.me/theorems/1b3c5a55-3548-5044-8afc-1d60e3314596
-- title:
--   Original early-history and elapsed-copy late tests imply the whole spliced history test
-- statement:
--   Use the adapted earlier cylinder version before the splice, the conditional copy compensator after it, and extend finite cylinder equality to the full earlier sigma-algebra.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Cylinders

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_spliced_full_history_compensation {Ω ξ β : Type} [m : MeasurableSpace Ω] [MeasurableSpace ξ] [Nonempty ξ]
    [MeasurableSpace β]
    (P : Measure Ω) (Q : Measure ξ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (F : Filtration ℝ≥0 m) (H H' : ℝ≥0 → Ω → β)
    (hAdapt : ∀ t, Measurable[F t] (H' t)) (hVersions : ∀ t, H' t =ᵐ[P] H t)
    (V : ℝ≥0 → Ω × ξ → β) (hV : ∀ t, Measurable (V t))
    (L : Ω → ℝ≥0∞) (hL : Measurable L) (a : ℝ≥0)
    (hBefore : ∀ᵐ w ∂P, ∀ (t : ℝ≥0) (z : ξ), (t : ℝ≥0∞) ≤ L w → V t (w,z) = H t w)
    (D' : Set Ω) (hD' : MeasurableSet[F a] D')
    (hW : ∀ᵐ w ∂P, w ∈ D' ↔ (a : ℝ≥0∞) ≤ L w)
    (M N : Ω × ξ → ℝ) (hM : Integrable M (P.prod Q)) (hN : Integrable N (P.prod Q))
    (S R : Ω → ℝ)
    (hMeanM : ∀ᵐ w ∂P, (a : ℝ≥0∞) ≤ L w → (∫ z, M (w,z) ∂Q) = S w)
    (hMeanN : ∀ᵐ w ∂P, (a : ℝ≥0∞) ≤ L w → (∫ z, N (w,z) ∂Q) = R w)
    (hOriginal : ∀ A : Set Ω, MeasurableSet[F a] A → (∫ w in A, S w ∂P) = ∫ w in A, R w ∂P)
    (hCopy : ∀ (T : Finset {r : ℝ≥0 // r ≤ a}) (B : {r : ℝ≥0 // r ≤ a} → Set β),
      (∀ r, MeasurableSet (B r)) →
      ∀ᵐ w ∂P, L w < (a : ℝ≥0∞) →
        let C := {z : ξ | ∀ r ∈ T, V r.1 (w,z) ∈ B r}
        (∫ z in C, M (w,z) ∂Q) = ∫ z in C, N (w,z) ∂Q)
    (C : Set (Ω × ξ)) (hC : MeasurableSet[MeasurableSpace.comap
      (fun p : Ω × ξ => fun i : {r : ℝ≥0 // r ≤ a} => V i.1 p) inferInstance] C) :
    (∫ p in C, M p ∂(P.prod Q)) = ∫ p in C, N p ∂(P.prod Q) := by sorry
