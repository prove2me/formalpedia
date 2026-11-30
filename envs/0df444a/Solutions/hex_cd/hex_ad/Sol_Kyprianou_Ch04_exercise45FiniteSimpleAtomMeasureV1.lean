-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45FiniteSimpleAtomMeasureV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:33:30.136842+00:00
-- url     : https://prove2.me/submissions/70bc9fe4-8de6-4456-8ff8-fc81700fd0eb

import Theorems.hex_32.hex_41.Thm_Kyprianou_Ch04_exercise45SimpleAtomUnitV1
import Theorems.hex_7b.hex_23.Thm_Kyprianou_Ch04_exercise45SimpleAtomFilterV1
import Theorems.hex_17.hex_45.Thm_Kyprianou_Ch04_exercise45SimpleAtomTimeInjectiveV1
import Mathlib.MeasureTheory.Measure.Dirac
open MeasureTheory Filter Set
open scoped ENNReal Classical
set_option autoImplicit false

/-- An integer-valued finite atomic measure with simple time fibres has unit atoms. -/
theorem solution (μ : Measure (ℝ × ℝ)) (S : Finset (ℝ × ℝ))
    (hS : μ = ∑ p ∈ S, μ {p} • Measure.dirac p)
    (hNat : ∀ p : ℝ × ℝ, ∃ n : ℕ, μ {p} = n)
    (hSimple : ∀ t : ℝ, μ ({t} ×ˢ (univ : Set ℝ)) ≤ 1) :
    ∃ F : Finset (ℝ × ℝ),
      (∀ p, p ∈ F ↔ μ {p} = 1) ∧
      μ = ∑ p ∈ F, Measure.dirac p ∧
      (∀ p ∈ F, ∀ q ∈ F, p.1 = q.1 → p = q) := by
  classical
  have hUnit := Kyprianou.Ch04.exercise45SimpleAtomUnitV1 μ hNat hSimple
  obtain ⟨F,hMem,hEq⟩ := Kyprianou.Ch04.exercise45SimpleAtomFilterV1 μ S hS hUnit
  exact ⟨F,hMem,hEq,Kyprianou.Ch04.exercise45SimpleAtomTimeInjectiveV1 μ F hMem hSimple⟩
