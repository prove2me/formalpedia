-- Prove2me | solution 1 for BinaryTrinomials.T07_three_m_plus_one_eq_M
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:23:59.57615+00:00
-- url     : https://prove2.me/submissions/7756fe0b-baf4-4691-8b5d-7462dfd1b789

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Defs
import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem solution (k : Nat) : 3 * m_deg k + 1 = M_mod k := by
  have hp : ∀ k, pow4 k = 4 ^ k := by
    intro k; induction k with
    | zero => rfl
    | succ n ih => simp [pow4, ih, pow_succ]; ring
  have h3 : 4 ^ k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  simp only [m_deg, M_mod, hp]; omega
