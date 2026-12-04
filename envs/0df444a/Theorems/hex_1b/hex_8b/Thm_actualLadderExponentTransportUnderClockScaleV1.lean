-- Prove2me | Theorems.hex_1b.hex_8b.Thm_actualLadderExponentTransportUnderClockScaleV1
-- name    : actualLadderExponentTransportUnderClockScaleV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:14:28.160982+00:00
-- url     : https://prove2.me/theorems/1b8ba332-f07f-5796-906e-f7cc8c10d95e
-- title:
--   Transport of a full ladder exponent under deterministic clock scaling
-- statement:
--   Multiplying the local-time clock by a positive deterministic constant divides its bivariate ladder exponent by that constant, preserving the full complex transform, joint boundary continuity, and second-parameter holomorphy.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.7

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped Topology NNReal ENNReal
set_option autoImplicit false

theorem actualLadderExponentTransportUnderClockScaleV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (L M : NNReal → Ω → NNReal)
    (c : NNReal) (hc : 0 < c) (hScale : ∀ᵐ w ∂P, ∀ t, M t w = c * L t w)
    (k : ℂ → ℂ → ℂ)
    (hK : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ t : NNReal,
      (∫ w, let τ := inverseLocalTime L t w
        if τ = ⊤ then (0 : ℂ)
        else Complex.exp (-a * (↑((τ.untopD 0 : NNReal):ℝ):ℂ) -
          b * (↑(runningMaximum X (τ.untopD 0) w):ℂ)) ∂P) =
      Complex.exp (-(↑(t:ℝ):ℂ) * k a b))
    (hKC : ContinuousOn (fun p : ℂ × ℂ => k p.1 p.2)
      {p : ℂ × ℂ | 0 ≤ p.1.re ∧ 0 ≤ p.2.re})
    (hKH : ∀ a : ℂ, 0 < a.re → DifferentiableOn ℂ (k a) {b : ℂ | 0 < b.re}) :
    let j (a b : ℂ) := k a b / (↑(c:ℝ):ℂ)
    (∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ t : NNReal,
      (∫ w, let τ := inverseLocalTime M t w
        if τ = ⊤ then (0 : ℂ)
        else Complex.exp (-a * (↑((τ.untopD 0 : NNReal):ℝ):ℂ) -
          b * (↑(runningMaximum X (τ.untopD 0) w):ℂ)) ∂P) =
      Complex.exp (-(↑(t:ℝ):ℂ) * j a b)) ∧
     ContinuousOn (fun p : ℂ × ℂ => j p.1 p.2)
      {p : ℂ × ℂ | 0 ≤ p.1.re ∧ 0 ≤ p.2.re} ∧
     (∀ a : ℂ, 0 < a.re → DifferentiableOn ℂ (j a) {b : ℂ | 0 < b.re}) := by sorry
