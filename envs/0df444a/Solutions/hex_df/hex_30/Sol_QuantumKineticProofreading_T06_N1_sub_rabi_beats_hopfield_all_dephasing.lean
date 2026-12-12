-- Prove2me | solution 1 for QuantumKineticProofreading.T06_N1_sub_rabi_beats_hopfield_all_dephasing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:37:03.585976+00:00
-- url     : https://prove2.me/submissions/e0c4bc36-edaf-4bed-8700-c8be25d4d080

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA
import Theorems.hex_47.hex_e4.Thm_QuantumKineticProofreading_T05_N1_hopfield_gap_factorization
import Theorems.hex_03.hex_de.Thm_QuantumKineticProofreading_int_mul_pos

open QuantumKineticProofreading

theorem solution (p q Om g gphi : Int)
    (hp : 0 < p) (hq : p < q) (hrabi : 4 * (Om * Om) * p < q * (g * g)) :
    q * q * n1DrivenNum p Om g gphi < p * p * n1DrivenDen p q Om g gphi := by
  have hfac := T05_N1_hopfield_gap_factorization p q Om g gphi
  have hqpos : 0 < q := by omega
  have hqp : 0 < q - p := by omega
  have hgap : 0 < q * (g * g) - 4 * (Om * Om) * p := by omega
  have h1 : 0 < p * p := int_mul_pos hp hp
  have h2 : 0 < p * p * q := int_mul_pos h1 hqpos
  have h3 : 0 < p * p * q * (q - p) := int_mul_pos h2 hqp
  have h4 : 0 < p * p * q * (q - p) * (q * (g * g) - 4 * (Om * Om) * p) := int_mul_pos h3 hgap
  omega
