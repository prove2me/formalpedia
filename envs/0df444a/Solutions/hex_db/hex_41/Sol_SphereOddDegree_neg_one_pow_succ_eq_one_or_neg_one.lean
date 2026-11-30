-- Prove2me | solution 1 for SphereOddDegree.neg_one_pow_succ_eq_one_or_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:41:31.821137+00:00
-- url     : https://prove2.me/submissions/a8364340-f10b-4205-8069-f28e5592342a

import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) :
    ((-1 : ℤ) ^ (n + 1)) = 1 ∨ ((-1 : ℤ) ^ (n + 1)) = -1 := by
  rcases Nat.even_or_odd (n + 1) with h | h
  · exact Or.inl (Even.neg_one_pow h)
  · exact Or.inr (Odd.neg_one_pow h)
end SphereOddDegree
