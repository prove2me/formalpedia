-- Prove2me | solution 1 for ConjectureCSharpExt.universal_order_le_24_covering_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:29:00.273023+00:00
-- url     : https://prove2.me/submissions/5c717f30-7015-4e1d-b33c-e519ed6a1b5c

import Definitions.hex_28.hex_b3.Def_ConjectureCSharpExt_94DRKF

open ConjectureCSharpExt

theorem solution :
    (∀ a k q p : Nat, 5 ≤ p → p ≤ k → 5 ≤ q → a = k * q → 25 ≤ a) ∧
    (∀ a k q : Nat, a ≤ 24 → 2 ≤ k → 5 ≤ q → a = k * q →
      (a = 18 → q = 9 → k = 2) ∧
      (a = 24 → q = 12 → k = 2)) ∧
    (2 % 3 = 2) := by
  refine ⟨?_, ?_, rfl⟩
  · intro a k q p hp hpk hq ha
    have h1 : 5 ≤ k := Nat.le_trans hp hpk
    have h2 : 5 * 5 ≤ k * q := Nat.mul_le_mul h1 hq
    omega
  · intro a k q ha hk hq heq
    refine ⟨?_, ?_⟩
    · intro ha18 hq9; subst ha18; subst hq9; omega
    · intro ha24 hq12; subst ha24; subst hq12; omega
