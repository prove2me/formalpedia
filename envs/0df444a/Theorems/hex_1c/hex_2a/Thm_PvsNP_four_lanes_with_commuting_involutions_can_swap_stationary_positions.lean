-- Prove2me | Theorems.hex_1c.hex_2a.Thm_PvsNP_four_lanes_with_commuting_involutions_can_swap_stationary_positions
-- name    : PvsNP.four_lanes_with_commuting_involutions_can_swap_stationary_positions
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T20:21:02.500687+00:00
-- url     : https://prove2.me/theorems/1c2acf8e-ed3a-524d-8ab9-8f263ac5ab9e
-- title:
--   Four lanes with two commuting involutions can swap stationary positions
-- statement:
--   Four lanes with velocities zero, one, minus one and zero admit two commuting involutions on the lane labels. Using one toggle at each of two positions, unit drift, and a final pair of toggles, packets initially in the stationary lane at these positions exchange places while other stationary packets stay put.
-- source:
--   Four-lane binary-label routing by fixed position drift.

import Mathlib

theorem PvsNP.four_lanes_with_commuting_involutions_can_swap_stationary_positions :
    ∃ (Lane : Type) (finite : Fintype Lane) (rest : Lane)
      (east west : Lane → Lane) (velocity : Lane → ℤ),
      @Fintype.card Lane finite = 4 ∧
      (∀ l, east (east l) = l ∧ west (west l) = l ∧ east (west l) = west (east l)) ∧
      (∀ l, -1 ≤ velocity l ∧ velocity l ≤ 1) ∧
      let move := fun p : ℤ × Lane => (p.1 + velocity p.2, p.2)
      let launch := fun (a b : ℤ) (p : ℤ × Lane) =>
        move (p.1, if p.1 = a then east p.2 else if p.1 = b then west p.2 else p.2)
      let dock := fun (a b : ℤ) (p : ℤ × Lane) =>
        move (p.1, if p.1 = b then east p.2 else if p.1 = a then west p.2 else p.2)
      ∀ a b x : ℤ, a < b →
        dock a b ((move^[(b - a).toNat - 1]) (launch a b (x, rest))) =
          (if x = a then b else if x = b then a else x, rest) := by sorry
