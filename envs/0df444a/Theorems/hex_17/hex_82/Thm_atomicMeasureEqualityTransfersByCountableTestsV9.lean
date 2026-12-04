-- Prove2me | Theorems.hex_17.hex_82.Thm_atomicMeasureEqualityTransfersByCountableTestsV9
-- name    : atomicMeasureEqualityTransfersByCountableTestsV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:55:15.786081+00:00
-- url     : https://prove2.me/theorems/1782459a-e756-5841-bfec-2d0f7e0556a9
-- title:
--   Transfer atomic measure equality by countable tests
-- statement:
--   Atomic measures on finite slabs remain equal under law transfer when countable cylinder evaluations agree.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem atomicMeasureEqualityTransfersByCountableTestsV9
    {Ω W E : Type} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace E]
    (P : Measure Ω) (f : Ω → W) (hf : Measurable f)
    (C : Nat → Set E) (hC : ∀ j, MeasurableSet (C j))
    (hSep : ∀ x y : E, (∀ j, x ∈ C j ↔ y ∈ C j) → x = y)
    (B : Nat → Set E) (hB : ∀ j, MeasurableSet (B j))
    (hCover : ⋃ j, B j = Set.univ)
    (N M : W → Measure E) (hN : Measurable N) (hM : Measurable M)
    (hSource : ∀ᵐ w ∂P, N (f w) = M (f w))
    (hFinite : ∀ᵐ z ∂(Measure.map f P), ∀ j, N z (B j) ≠ ⊤ ∧ M z (B j) ≠ ⊤)
    (hAtomic : ∀ᵐ z ∂(Measure.map f P), ∃ A A' : Set E,
      N z = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      M z = Measure.sum (fun a : A' => Measure.dirac a.val)) :
    ∀ᵐ z ∂(Measure.map f P), N z = M z := by sorry
