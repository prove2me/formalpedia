-- Prove2me | solution 1 for RamseyLB.sunflower_erdos_rado
-- status  : ACCEPTED   (disprove)
-- author  : @mambocab
-- created : 2026-12-13T14:21:23.869217+00:00
-- url     : https://prove2.me/submissions/f2798a10-cee7-4688-9525-980694dd1c67

import Definitions.hex_24.hex_08.Def_ramsey_lb_core

open RamseyLB MinKCutII.Main

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

-- Edges of two disjoint triangles: 6 sets of size 2, no 3-sunflower, yet 6 > (3 - 1) ^ 2.
def twoTriangles : Finset (Finset ℕ) :=
  {{0, 1}, {1, 2}, {0, 2}, {3, 4}, {4, 5}, {3, 5}}

theorem twoTriangles_noTriple : ∀ X ∈ twoTriangles, ∀ Y ∈ twoTriangles, ∀ Z ∈ twoTriangles,
    X ≠ Y → X ≠ Z → Y ≠ Z → X ∩ Y = X ∩ Z → X ∩ Y ≠ Y ∩ Z := by
  decide

theorem solution : ¬ (∀ d r : ℕ, IsSunflowerBound d r ((r - 1) ^ d)) := by
  intro h
  obtain ⟨G, hG, hcard, C, hC⟩ :=
    h 2 3 twoTriangles (by decide) (by decide)
  obtain ⟨X, Y, Z, hXY, hXZ, hYZ, rfl⟩ := Finset.card_eq_three.mp hcard
  have hX : X ∈ twoTriangles := hG (by simp)
  have hY : Y ∈ twoTriangles := hG (by simp)
  have hZ : Z ∈ twoTriangles := hG (by simp)
  exact twoTriangles_noTriple X hX Y hY Z hZ hXY hXZ hYZ
    ((hC X (by simp) Y (by simp) hXY).trans (hC X (by simp) Z (by simp) hXZ).symm)
    ((hC X (by simp) Y (by simp) hXY).trans (hC Y (by simp) Z (by simp) hYZ).symm)

