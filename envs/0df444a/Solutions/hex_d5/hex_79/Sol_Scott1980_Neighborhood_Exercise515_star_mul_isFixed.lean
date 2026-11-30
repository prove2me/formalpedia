-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise515.star_mul_isFixed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T07:42:59.87423+00:00
-- url     : https://prove2.me/submissions/8d7db166-7ba1-4e0d-a960-847b8a8ded14

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Definitions.hex_37.hex_4d.Def_Scott1980_Neighborhood_Exercise515
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise515
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]

theorem solution (z v : Set S) : z * (star z * v) ∪ v = star z * v := by
  have hs : star z = z * star z ∪ 1 := by
    ext s
    constructor
    · rintro ⟨n, hn⟩
      cases n with
      | zero => exact Or.inr hn
      | succ n =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hn
        exact Or.inl ⟨a, ha, b, ⟨n, hb⟩, rfl⟩
    · rintro (⟨a, ha, b, ⟨n, hb⟩, rfl⟩ | h)
      · exact ⟨n + 1, a, ha, b, hb, rfl⟩
      · exact ⟨0, h⟩
  conv_rhs => rw [hs]
  rw [Set.union_mul, one_mul, mul_assoc]

