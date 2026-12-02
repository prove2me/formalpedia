-- Prove2me | solution 1 for Besicovitch.Example.squareWave_add_squareWave_of_adjacent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:58:26.463122+00:00
-- url     : https://prove2.me/submissions/00ffe073-d7a7-4d91-ae65-c609abfb46a7

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Finset
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {n : ℕ} {x y : ℝ}
    (h : cellIndex n y = cellIndex n x + 1 ∨ cellIndex n x = cellIndex n y + 1) :
    squareWave n x + squareWave n y = 0 := by
  have key : ∀ a : ℤ, (if Even a then -jumpHeight n else jumpHeight n) +
      (if Even (a + 1) then -jumpHeight n else jumpHeight n) = 0 := by
    intro a
    by_cases ha : Even a
    · have h1 : ¬ Even (a + 1) := by rw [Int.even_add_one]; exact not_not.mpr ha
      simp [ha, h1]
    · have h1 : Even (a + 1) := Int.even_add_one.mpr ha
      simp [ha, h1]
  unfold squareWave
  rcases h with h | h
  · rw [h]; exact key _
  · rw [h, add_comm]; exact key _
end Besicovitch.Example
