-- Prove2me | solution 2 for IntegralResistanceCore.balanced_bipartite_chain_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:14:23.34025+00:00
-- url     : https://prove2.me/submissions/3f333ac8-9f30-427b-98f1-e68989f86e80

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore

theorem solution (a : Nat) :
    2 * a ∣ 2 * (a * a) := by
  refine ⟨a, ?_⟩
  rw [Nat.mul_assoc]
