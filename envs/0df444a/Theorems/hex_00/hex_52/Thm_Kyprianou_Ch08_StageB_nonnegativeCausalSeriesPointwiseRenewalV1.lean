-- Prove2me | Theorems.hex_00.hex_52.Thm_Kyprianou_Ch08_StageB_nonnegativeCausalSeriesPointwiseRenewalV1
-- name    : Kyprianou.Ch08.StageB.nonnegativeCausalSeriesPointwiseRenewalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:36:47.20265+00:00
-- url     : https://prove2.me/theorems/005201cc-bc24-53a2-b3c0-cec4179f39d2
-- title:
--   Pointwise renewal equation for the sum of nonnegative convolution iterates
-- statement:
--   The pointwise sum of nonnegative convolution iterates satisfies the renewal equation whenever it is summable and each convolution integrable.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

open MeasureTheory Filter Set
set_option autoImplicit false
set_option maxHeartbeats 350000

theorem Kyprianou.Ch08.StageB.nonnegativeCausalSeriesPointwiseRenewalV1 (κ : ℝ → ℝ) (F : ℕ → ℝ → ℝ)
    (hκ : ∀ x, 0 ≤ κ x) (hF : ∀ n x, 0 ≤ F n x)
    (hF0 : F 0 = κ)
    (hFrec : ∀ n : ℕ, ∀ x : ℝ, F (n+1) x = ∫ y, κ y * F n (x-y))
    (hI : ∀ (n : ℕ) (x : ℝ), Integrable (fun y => κ y * F n (x-y)) volume)
    (hSum : ∀ x : ℝ, Summable (fun n => F n x)) :
    let R := fun x : ℝ => ∑' n : ℕ, F n x
    ∀ x : ℝ, R x = κ x + ∫ y, κ y * R (x-y) := by sorry
