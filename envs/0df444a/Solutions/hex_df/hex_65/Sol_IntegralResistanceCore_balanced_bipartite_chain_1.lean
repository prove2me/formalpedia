-- Prove2me | solution 1 for IntegralResistanceCore.balanced_bipartite_chain_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:12:03.411908+00:00
-- url     : https://prove2.me/submissions/897a5217-b797-43d9-9621-e63f9f4e4dd4

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore
theorem solution (a : Nat) :
    2 * a ∣ 2 * (a * a) := by
  exact ⟨a, by rw [Nat.mul_assoc]⟩
