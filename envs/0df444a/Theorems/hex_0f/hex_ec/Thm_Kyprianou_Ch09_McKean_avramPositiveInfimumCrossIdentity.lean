-- Prove2me | Theorems.hex_0f.hex_ec.Thm_Kyprianou_Ch09_McKean_avramPositiveInfimumCrossIdentity
-- name    : Kyprianou.Ch09.McKean.avramPositiveInfimumCrossIdentity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T04:54:25.654193+00:00
-- url     : https://prove2.me/theorems/0fec5e14-e45b-5e74-abf4-5f19676c29e3
-- title:
--   Pole-free positive-discount infimum identity
-- statement:
--   Cancel the actual upward supremum factor in the Avram Wiener–Hopf identity below the root.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The positive-discount killed running infimum has the pole-free
Wiener–Hopf transform identity below the positive root, on the actual
Avram source path and a standard exponential clock. -/

theorem Kyprianou.Ch09.McKean.avramPositiveInfimumCrossIdentity {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P F) (q φ b : ℝ)
    (hq : 0 < q) (hφ : 0 < φ) (hRoot : X.ψ φ = q)
    (hb : 0 ≤ b) (hbφ : b < φ) (hGap : X.ψ b < q)
    (hI : AEMeasurable (fun p : Ω × ℝ => sInf {y : ℝ | ∃ t : ℝ≥0,
      t ≤ p.2.toNNReal ∧ y = X.X t p.1}) (P.prod (expMeasure q)))
    (hI0 : ∀ᵐ p : Ω × ℝ ∂(P.prod (expMeasure q)),
      sInf {y : ℝ | ∃ t : ℝ≥0, t ≤ p.2.toNNReal ∧ y = X.X t p.1} ≤ 0) :
    φ * (q-X.ψ b) * (∫ p : Ω × ℝ, Real.exp
        (b * sInf {y : ℝ | ∃ t : ℝ≥0, t ≤ p.2.toNNReal ∧ y = X.X t p.1})
      ∂(P.prod (expMeasure q))) = q*(φ-b) := by sorry
