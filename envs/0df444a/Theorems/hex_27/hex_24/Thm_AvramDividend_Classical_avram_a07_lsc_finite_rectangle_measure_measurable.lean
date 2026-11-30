-- Prove2me | Theorems.hex_27.hex_24.Thm_AvramDividend_Classical_avram_a07_lsc_finite_rectangle_measure_measurable
-- name    : AvramDividend.Classical.avram_a07_lsc_finite_rectangle_measure_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:31:14.657056+00:00
-- url     : https://prove2.me/theorems/2724a394-3a03-5e7b-bfd1-9c2824fe4d5b
-- title:
--   Finite real-time rectangle random measure measurability from prefix counts
-- statement:
--   For an arbitrary sigma algebra on the sample space, measurable prefix rectangle counts and finite mass on a bounded time-mark rectangle imply measurability of the entire restricted random measure. The generating pi-system uses real time half-lines and all measurable mark sets.
-- source:
--   Generating pi-system of time half-lines and measurable mark sets; Mathlib GiryMonad.

import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Prod
open MeasureTheory MeasurableSpace Set
open scoped ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_a07_lsc_finite_rectangle_measure_measurable {Ω : Type*} [MeasurableSpace Ω]
    (M : Ω → Measure (ℝ × ℝ)) (s t : ℝ) (B : Set ℝ)
    (hB : MeasurableSet B)
    (hf : ∀ ω, M ω (Ioc s t ×ˢ B) < ⊤)
    (hRect : ∀ u : ℝ, ∀ A : Set ℝ, MeasurableSet A →
      Measurable (fun ω => M ω (Ioc s u ×ˢ A))) :
    Measurable (fun ω => (M ω).restrict (Ioc s t ×ˢ B)) := by sorry
