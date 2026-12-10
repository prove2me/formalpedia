-- Prove2me | solution 1 for BinaryTrinomials.T05_degree_even_mod_four
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:23:06.425943+00:00
-- url     : https://prove2.me/submissions/6741bd60-c099-4fc5-918d-f78aef3df8e1

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Defs
import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem solution (k : Nat) (hk : 1 ≤ k) : m_deg k % 4 = 2 := by
  have hp : ∀ k, pow4 k = 4 ^ k := by
    intro k; induction k with
    | zero => rfl
    | succ n ih => simp [pow4, ih, pow_succ]; ring
  have h3 : 4 ^ (k-1) % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have : 4 ^ k = 4 * 4 ^ (k-1) := by rw [← Nat.sub_add_cancel hk, pow_add]; simp; ring
  simp only [m_deg, hp]; omega
