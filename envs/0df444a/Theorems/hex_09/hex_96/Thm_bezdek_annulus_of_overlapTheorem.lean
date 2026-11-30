-- Prove2me | Theorems.hex_09.hex_96.Thm_bezdek_annulus_of_overlapTheorem
-- name    : bezdek_annulus_of_overlapTheorem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:15:35.484231+00:00
-- url     : https://prove2.me/theorems/0996a12c-a8bf-5661-9e08-9eb631bf3c9c
-- title:
--   bezdek annulus of overlap Theorem: bezdek annulus of overlap Theorem
-- statement:
--   The comparator statement, assuming the quantitative overlap theorem.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/Solution.lean#L28-L62
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/Solution.lean#L28-L62

module
public import Mathlib
public import Definitions.hex_11.hex_2c.Def_PlanksLean_Overlap_Main
public import Definitions.hex_75.hex_e2.Def_PlanksLean_Solution
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators InnerProductSpace

theorem bezdek_annulus_of_overlapTheorem {c : ℝ} (hc : 0 < c)
    (hov : Annulus.OverlapTheoremWith c) :
    ∃ r : ℝ,
      0 < r ∧
      ∀ {n : ℕ}
        (u : Fin n → Plane)
        (a w : Fin n → ℝ),
        (∀ i, ‖u i‖ = 1) →
        (∀ i, 0 ≤ w i) →
        (∀ x : Plane,
          r ≤ ‖x‖ →
          ‖x‖ ≤ 1 →
          ∃ i,
            |⟪x, u i⟫_ℝ - a i| ≤ w i / 2) →
        2 ≤ ∑ i, w i := by sorry
