-- Prove2me | solution 1 for SimplicialHodgeSNFCore.cross_k2_g3_mod3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:12:26.890594+00:00
-- url     : https://prove2.me/submissions/299b891c-4b26-41eb-a059-11d648fd7c44

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem solution (r : Nat) (hr : 3 <= r) :
    Nat.gcd 3 (2 * (r - 3)) = Nat.gcd 3 r := by
  have hr3 : r % 3 < 3 := Nat.mod_lt r (by decide)
  have hg1 : ∀ x : Nat, Nat.gcd 3 x = Nat.gcd 3 (x % 3) := by
    intro x; rw [Nat.gcd_rec 3 x, Nat.gcd_comm]
  rw [hg1 (2 * (r - 3)), hg1 r]
  have hmod : (2 * (r - 3)) % 3 = (2 * (r % 3)) % 3 := by omega
  rw [hmod]
  match h : r % 3 with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | _ + 3 => omega
