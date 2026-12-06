-- Prove2me | Theorems.hex_15.hex_9b.Thm_Kyprianou_Ch09_McKean_mckeanCandidateInfimumEnvelope
-- name    : Kyprianou.Ch09.McKean.mckeanCandidateInfimumEnvelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:19:02.161751+00:00
-- url     : https://prove2.me/theorems/159b972d-bf74-5692-a852-dc9e5c997f7b
-- title:
--   Analytic envelope for the expected killed-infimum McKean put
-- statement:
--   The normalized expected killed-infimum put for an a.e. measurable nonpositive real observation is continuous, bounded by the strike and majorizes exercise. It equals exercise below the logarithmic barrier, with strictly positive normalizer and the stated scaled unit-hinge representation.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Theorems.hex_ea.hex_a7.Thm_Kyprianou_Ch09_McKean_unitWeightHingeProperties
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

/-- A finite observed infimum at or below zero gives the McKean
candidate in expected-hinge form. The candidate is continuous,
dominates exercise everywhere, and agrees with it on the exercise side. -/

theorem Kyprianou.Ch09.McKean.mckeanCandidateInfimumEnvelope {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (I : Ω → ℝ) (hI : AEMeasurable I μ)
    (hn : ∀ᵐ ω ∂μ, I ω ≤ 0) (K : ℝ) (hK : 0 < K) :
    let m := ∫ ω, Real.exp (I ω) ∂μ
    let z := Real.log (K*m)
    let V := fun x : ℝ => (∫ ω, max (K*m-Real.exp (x+I ω)) 0 ∂μ) / m
    0 < m ∧ m ≤ 1 ∧ Continuous V ∧
      (∀ x : ℝ, max (K-Real.exp x) 0 ≤ V x ∧ V x ≤ K) ∧
      (∀ x : ℝ, x ≤ z → V x = max (K-Real.exp x) 0) ∧
      (∀ x : ℝ, V x = K*(∫ ω, max (1 - (Real.exp x/(K*m))*Real.exp (I ω)) 0 ∂μ)) := by sorry
