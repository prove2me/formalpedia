-- Prove2me | solution 1 for QuantumKExtendibility.td_phase1_second_eigenvalue_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:33:14.783139+00:00
-- url     : https://prove2.me/submissions/326eabba-8cff-4008-9ffa-5666501a2ff2

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0
import Theorems.hex_af.hex_f0.Thm_QuantumKExtendibility_int_sq_nonneg
import Theorems.hex_52.hex_e0.Thm_QuantumKExtendibility_td_phase1_second_eigenvalue_cubic_identity

open QuantumKExtendibility

theorem solution (k : Int) (hk : 1 ≤ k) :
    (3 * k - 1) * (3 * k - 1) ≤ (2 * k - 1) * ((k + 1) * (k + 1)) := by
  have hid := td_phase1_second_eigenvalue_cubic_identity k
  have hnn : 0 ≤ (k - 1) * (k - 1) * (k - 1) :=
    Int.mul_nonneg (int_sq_nonneg (k - 1)) (by omega)
  omega
