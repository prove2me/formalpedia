-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.cert_Z2xZ2xZ4_h010_6_6_4_partition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:36:07.080289+00:00
-- url     : https://prove2.me/submissions/73e73283-457f-49db-b757-b676e299e9fc

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution :
    z224_b1.length = 6 ∧ z224_b2.length = 6 ∧ z224_b3.length = 4 ∧
    z224_sum z224_b1 = (0, 0, 0) ∧ z224_sum z224_b2 = (0, 0, 0) ∧ z224_sum z224_b3 = (0, 0, 0) ∧
    z224_h_compat z224_b1 = true ∧ z224_h_compat z224_b2 = true ∧ z224_h_compat z224_b3 = true ∧
    z224_all_elems.all (fun x => (z224_b1 ++ z224_b2 ++ z224_b3).contains x) = true ∧
    (z224_b1 ++ z224_b2 ++ z224_b3).length = 16 := by
  decide
