-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.compensated_history_identity_on_independently_spliced_product_cylinders
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:51:27.388944+00:00
-- url     : https://prove2.me/submissions/58a67ccd-a9ae-4206-aa46-992f80dd5fa6

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Theorems.hex_5c.hex_f0.Thm_Kyprianou_Ch10_LampertiRepair_product_compensated_history_identity_from_early_and_late_sections
open MeasureTheory Set
set_option autoImplicit false
theorem solution {Ω ξ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    (P : Measure Ω) (Q : Measure ξ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (D A : Set Ω) (C : Set (Ω × ξ)) (hD : MeasurableSet D)
    (hA : MeasurableSet A) (hAD : A ⊆ D) (hC : MeasurableSet C)
    (hBeforeCylinder : C ∩ (D ×ˢ (univ : Set ξ)) = A ×ˢ (univ : Set ξ))
    (M N : Ω × ξ → ℝ) (hM : Integrable M (P.prod Q)) (hN : Integrable N (P.prod Q))
    (S R : Ω → ℝ)
    (hMmean : ∀ᵐ w ∂(P.restrict A), (∫ z, M (w,z) ∂Q) = S w)
    (hNmean : ∀ᵐ w ∂(P.restrict A), (∫ z, N (w,z) ∂Q) = R w)
    (hEarly : (∫ w in A, S w ∂P) = ∫ w in A, R w ∂P)
    (hLate : ∀ᵐ w ∂(P.restrict Dᶜ),
      (∫ z in {z | (w,z) ∈ C}, M (w,z) ∂Q) =
        ∫ z in {z | (w,z) ∈ C}, N (w,z) ∂Q) :
    (∫ p in C, M p ∂(P.prod Q)) = ∫ p in C, N p ∂(P.prod Q) := by
  have H (w : Ω) (hw : w ∈ D) (z : ξ) : (w,z) ∈ C ↔ w ∈ A := by
    have H' := Set.ext_iff.mp hBeforeCylinder (w,z)
    simpa [hw] using H'
  have e (J : Ω × ξ → ℝ) :
      (∫ w in D, ∫ z in {z | (w,z) ∈ C}, J (w,z) ∂Q ∂P) =
        ∫ w in A, ∫ z, J (w,z) ∂Q ∂P := by
    have He : (fun w : Ω => A.indicator (fun w => ∫ z, J (w,z) ∂Q) w) =ᵐ[P.restrict D]
        fun w => ∫ z in {z | (w,z) ∈ C}, J (w,z) ∂Q := by
      filter_upwards [ae_restrict_mem hD] with w hw
      by_cases hwA : w ∈ A
      · have hu : {z : ξ | (w,z) ∈ C} = univ := eq_univ_of_forall (fun z => (H w hw z).mpr hwA)
        simp [hu,hwA]
      · have hz : {z : ξ | (w,z) ∈ C} = ∅ := by
          exact eq_empty_iff_forall_notMem.mpr (fun z h => hwA ((H w hw z).mp h))
        simp [hz,hwA]
    rw [← integral_congr_ae He,integral_indicator hA,Measure.restrict_restrict hA, inter_eq_left.mpr hAD]
  apply Kyprianou.Ch10.LampertiRepair.product_compensated_history_identity_from_early_and_late_sections P Q D C hD hC M N hM hN
  · rw [e,e,integral_congr_ae hMmean,integral_congr_ae hNmean]
    exact hEarly
  · exact hLate
