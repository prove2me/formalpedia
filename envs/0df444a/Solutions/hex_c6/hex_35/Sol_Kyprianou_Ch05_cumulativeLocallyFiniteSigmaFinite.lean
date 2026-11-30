-- Prove2me | solution 1 for Kyprianou.Ch05.cumulativeLocallyFiniteSigmaFinite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:56:34.278441+00:00
-- url     : https://prove2.me/submissions/c9846424-c9ac-4a74-acdc-b2e453bde204

import Mathlib
import Theorems.hex_9c.hex_3c.Thm_Kyprianou_Ch05_cumulativeIicEqSupported
open MeasureTheory Set
open scoped ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

/-- Exhaust the real line by lower half-lines of finite measure. -/
theorem solution (U : Measure Real) (hs : U (Iio 0) = 0)
    (hf : ∀ x : Real, U (Icc 0 x) < ⊤) : SigmaFinite U := by
  let S : Set (Set Real) := range (fun n : Nat => Iic (n : Real))
  apply U.sigmaFinite_of_countable (S := S) (countable_range _)
  · rintro s ⟨n,rfl⟩
    rw [cumulativeIicEqSupported U hs]
    exact hf _
  · ext x
    simp only [S,mem_sUnion,mem_range,mem_univ,iff_true]
    obtain ⟨n,hn⟩ := exists_nat_ge x
    exact ⟨Iic (n : Real),⟨n,rfl⟩,hn⟩
