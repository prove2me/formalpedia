-- Prove2me | Theorems.hex_3d.hex_f0.Thm_boundedTestIntegralDifferenceLeExceptionalEventMassV1
-- name    : boundedTestIntegralDifferenceLeExceptionalEventMassV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T06:57:01.2871+00:00
-- url     : https://prove2.me/theorems/3df07b5c-6d78-5e8b-8235-b9f2eea0bf9e
-- title:
--   Bounded test comparison on a shared probability space
-- statement:
--   Suppose two almost-everywhere measurable real tests on a finite measure space take values in [0,1] almost everywhere and agree almost everywhere outside a measurable exceptional set. Then the absolute difference of their integrals is at most the mass of the exceptional set. In particular, on a probability space the bound is the probability of the event on which the tests may disagree.
-- source:
--   Kyprianou (2006), correction of Theorem 7.11: finite-jump coupling comparison

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open Set MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

theorem boundedTestIntegralDifferenceLeExceptionalEventMassV1
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (A : Set Ω) (hA : MeasurableSet A) (f g : Ω → ℝ)
    (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    (hfb : ∀ᵐ w ∂P, f w ∈ Icc 0 1) (hgb : ∀ᵐ w ∂P, g w ∈ Icc 0 1)
    (heq : ∀ᵐ w ∂P, w ∉ A → f w = g w) :
    |(∫ w, f w ∂P) - (∫ w, g w ∂P)| ≤ P.real A := by sorry
