-- Prove2me | solution 2 for LogRankBarrierSharp.gl3q_octahedral_order_divisors
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:54:13.922838+00:00
-- url     : https://prove2.me/submissions/761c9453-0910-4f5a-91f9-ea4c3e03bbf0

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution (m d : Nat)
    (hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 ∨ m = 8 ∨ m = 12 ∨ m = 16 ∨ m = 24 ∨ m = 48)
    (hd : 4 ≤ d) (hdiv : m % d = 0) :
    d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 12 ∨ d = 16 ∨ d = 24 ∨ d = 48 := by
  have hd48 : 48 % d = 0 := by
    have h48m : 48 % m = 0 := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hdiv) (Nat.dvd_of_mod_eq_zero h48m))
  have hle : d ≤ 48 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hd48)
  have hcheck : ∀ x : Fin 49, 4 ≤ x.val → 48 % x.val = 0 →
      x.val = 4 ∨ x.val = 6 ∨ x.val = 8 ∨ x.val = 12 ∨ x.val = 16 ∨ x.val = 24 ∨ x.val = 48 := by
    decide
  exact hcheck ⟨d, by omega⟩ hd hd48
