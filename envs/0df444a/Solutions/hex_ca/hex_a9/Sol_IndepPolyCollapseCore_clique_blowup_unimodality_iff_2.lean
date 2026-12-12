-- Prove2me | solution 2 for IndepPolyCollapseCore.clique_blowup_unimodality_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:10:45.248067+00:00
-- url     : https://prove2.me/submissions/422f94e3-e559-4e85-821d-4989c461b003

import Definitions.hex_21.hex_ab.Def_IndepPolyCollapseCore_9NX98X

open IndepPolyCollapseCore

theorem solution (c0 c1 c2 r : Int)
    (hr : 0 < r) :
    (c0 > c1 * r ∧ c1 * r < c2 * (r * r)) ↔
    (c2 * r > c1 ∧ c1 * r < c0) := by
  constructor
  · intro h
    refine ⟨?_, h.1⟩
    have hlt : c1 * r < (c2 * r) * r := by
      have hassoc : c2 * (r * r) = (c2 * r) * r := (Int.mul_assoc c2 r r).symm
      rw [← hassoc]
      exact h.2
    exact Int.lt_of_mul_lt_mul_right hlt (Int.le_of_lt hr)
  · intro h
    refine ⟨h.2, ?_⟩
    have hmul : c1 * r < (c2 * r) * r := Int.mul_lt_mul_of_pos_right h.1 hr
    have hassoc : c2 * (r * r) = (c2 * r) * r := (Int.mul_assoc c2 r r).symm
    rw [hassoc]
    exact hmul
