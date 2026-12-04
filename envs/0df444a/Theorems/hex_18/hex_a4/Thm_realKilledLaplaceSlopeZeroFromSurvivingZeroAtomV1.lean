-- Prove2me | Theorems.hex_18.hex_a4.Thm_realKilledLaplaceSlopeZeroFromSurvivingZeroAtomV1
-- name    : realKilledLaplaceSlopeZeroFromSurvivingZeroAtomV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:42:08.740852+00:00
-- url     : https://prove2.me/theorems/18a45c3a-3c52-57b1-b75f-e8759f4dc68c
-- title:
--   A surviving atom at height zero forces zero Laplace slope
-- statement:
--   For the real killed Laplace transform on a probability space, a positive-probability surviving event at height zero bounds the exponent uniformly on the nonnegative real axis; its linear slope is zero.
-- source:
--   Kyprianou (2006), Chapter 7, Lemma 7.10 proof

import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem realKilledLaplaceSlopeZeroFromSurvivingZeroAtomV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A S : Set Ω) (hA : MeasurableSet A) (hS : MeasurableSet S) (hAS : A ⊆ S)
    (hPos : 0 < P A) (Y : Ω → ℝ) (hYm : AEMeasurable Y P)
    (hY : ∀ᵐ w ∂P, 0 ≤ Y w) (hZero : ∀ w ∈ A, Y w = 0)
    (κ : ℝ → ℝ) (hLaw : ∀ q : ℝ, 0 ≤ q →
      (∫ w, S.indicator (fun z => Real.exp (-q * Y z)) w ∂P) = Real.exp (-κ q)) :
    Tendsto (fun q : ℝ => κ q / q) atTop (𝓝 0) := by sorry
