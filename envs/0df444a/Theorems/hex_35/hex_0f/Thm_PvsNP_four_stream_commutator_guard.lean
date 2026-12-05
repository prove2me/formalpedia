-- Prove2me | Theorems.hex_35.hex_0f.Thm_PvsNP_four_stream_commutator_guard
-- name    : PvsNP.four_stream_commutator_guard
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T02:45:37.852258+00:00
-- url     : https://prove2.me/theorems/350fa816-0214-52f2-97eb-84dde42dd2a5
-- title:
--   A noncommuting pair gives a four-factor Boolean disjointness guard
-- statement:
--   Let two Boolean choices independently pick either the group identity or one of two fixed noncommuting elements. The ordered product of the picks followed by their respective inverses equals the identity exactly when the Boolean choices are not simultaneously true.
-- source:
--   The commutator identity applied to synchronous compressed disjointness. Related wreath-product hardness: Markus Lohrey, Word Problems on Compressed Words, doi:10.1137/S0097539704445950.

import Mathlib

theorem PvsNP.four_stream_commutator_guard {G : Type} [Group G] (g h : G) (noncommute : ¬ Commute g h) (a b : Bool) :
    let u := if a then g else 1
    let v := if b then h else 1
    u * v * u⁻¹ * v⁻¹ = 1 ↔ ¬ (a = true ∧ b = true) := by sorry
