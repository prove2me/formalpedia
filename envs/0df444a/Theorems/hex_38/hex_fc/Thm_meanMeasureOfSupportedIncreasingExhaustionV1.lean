-- Prove2me | Theorems.hex_38.hex_fc.Thm_meanMeasureOfSupportedIncreasingExhaustionV1
-- name    : meanMeasureOfSupportedIncreasingExhaustionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:57:44.853157+00:00
-- url     : https://prove2.me/theorems/38fce350-9859-5102-b462-36d9958c7389
-- title:
--   Expected jump counts on an increasing support exhaustion
-- statement:
--   Apply measure continuity from below pathwise inside the expected count and then the monotone convergence theorem.

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem meanMeasureOfSupportedIncreasingExhaustionV1
    {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) (M : Ω → Measure A) (μ : Measure A)
    (S C : Set A) (B : ℕ → Set A) (hB : ∀ n, MeasurableSet (B n))
    (hC : MeasurableSet C) (hMono : Monotone B) (hCover : (⋃ n, B n) = S)
    (hM : ∀ᵐ w ∂P, M w (C ∩ S) = M w C) (hμ : μ (C ∩ S) = μ C)
    (hMeas : ∀ n, AEMeasurable (fun w => M w (C ∩ B n)) P)
    (hMean : ∀ n, (∫⁻ w, M w (C ∩ B n) ∂P) = μ (C ∩ B n)) :
    (∫⁻ w, M w C ∂P) = μ C  := by sorry
