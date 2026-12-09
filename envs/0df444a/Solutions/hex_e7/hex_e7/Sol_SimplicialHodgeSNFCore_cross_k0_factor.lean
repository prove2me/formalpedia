-- Prove2me | solution 1 for SimplicialHodgeSNFCore.cross_k0_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:11:42.292667+00:00
-- url     : https://prove2.me/submissions/32c51f6e-0e1c-4d99-8e69-6f86fc67245b

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem solution (r : Nat) (hr : 1 <= r) :
    (2 * (r - 1)) * (2 * (r - 1) + 2) = 4 * r * (r - 1) := by
  have h1 : 2 * (r - 1) + 2 = 2 * r := by omega
  rw [h1]
  calc 2 * (r - 1) * (2 * r) = 2 * ((r - 1) * (2 * r)) := Nat.mul_assoc _ _ _
    _ = 2 * (2 * r * (r - 1)) := by rw [Nat.mul_comm (r - 1) (2 * r)]
    _ = 4 * r * (r - 1) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
