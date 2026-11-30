-- Prove2me | Theorems.hex_44.hex_35.Thm_KleeWalkup67_FiveStep_cube_antipodes
-- name    : KleeWalkup67.FiveStep.cube_antipodes
-- status  : Proved
-- author  : @Igor Valuev
-- created : 2026-11-27T09:24:30.454808+00:00
-- url     : https://prove2.me/theorems/44359f7c-4b85-47c7-8d1e-edba4c92045f
-- title:
--   Opposite vertices of a $d$-cube require at least $d$ edge steps
-- statement:
--   The cube $[-1,1]^d$ has a bounded, irredundant presentation by its $2d$ coordinate halfspaces. Its all-minus-one and all-plus-one corners are vertices. Every walk of $L$ edge or stationary steps between these corners satisfies
--   $$d\le L.$$
--
--   The $d$-cube is the product of $d$ intervals. Each edge can change only one coordinate, while the two corners differ in every coordinate. In dimension five this supplies the witness for the lower bound in Klee–Walkup's Theorem 4.3.
-- source:
--   V. Klee and D. W. Walkup, The d-step conjecture for polyhedra of dimension d < 6, Acta Math. 117 (1967), 53–78, Proposition 1.3 (p. 57), applied to intervals, and Theorem 4.3 (p. 72). https://doi.org/10.1007/BF02395040

import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra

namespace KleeWalkup67.FiveStep

theorem cube_antipodes (d : ℕ) :
    ∃ (a : Fin (d + d) → EuclideanSpace ℝ (Fin d)) (b : Fin (d + d) → ℝ),
      Hirsch.Hpoly a b = {z | ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1} ∧
      IsFacetPresentation a b ∧ Bornology.IsBounded (Hirsch.Hpoly a b) ∧
      let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ => (-1 : ℝ))
      let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ => (1 : ℝ))
      u ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b) ∧
      v ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b) ∧
      ∀ L, Hirsch.Reach (Hirsch.Hpoly a b) L u v → d ≤ L := by sorry

end KleeWalkup67.FiveStep
