-- Prove2me | solution 1 for PauliWeylQuantumRicci.bloch_phi1_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:22:17.011294+00:00
-- url     : https://prove2.me/submissions/cc3f9261-6d4f-43ae-b223-07b7fe2b87f5

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2
import Theorems.hex_b3.hex_84.Thm_PauliWeylQuantumRicci_int_sq_nonneg

open PauliWeylQuantumRicci

theorem solution (d1 d2 w3 v2 v3 : Int)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hw3 : 0 ≤ w3) :
    0 ≤ blochQ1 d1 d2 w3 v2 v3 := by
  unfold blochQ1
  dsimp only
  have hg2 : 0 ≤ 2 * (w3 + d2 + d1 + w3) := by omega
  have hd21 : 0 ≤ 2 * (w3 + d2 + d1 + w3) - 2 * (w3 + d2 + w3) := by omega
  have hg3 : 0 ≤ 2 * (w3 + d2 + d1 + (w3 + d2)) := by omega
  have hd31 : 0 ≤ 2 * (w3 + d2 + d1 + (w3 + d2)) - 2 * (w3 + d2 + w3) := by omega
  have ht1 : 0 ≤ 2 * (w3 + d2 + d1 + w3) * (2 * (w3 + d2 + d1 + w3) - 2 * (w3 + d2 + w3)) * (v2 * v2) :=
    Int.mul_nonneg (Int.mul_nonneg hg2 hd21) (int_sq_nonneg v2)
  have ht2 : 0 ≤ 2 * (w3 + d2 + d1 + (w3 + d2)) * (2 * (w3 + d2 + d1 + (w3 + d2)) - 2 * (w3 + d2 + w3)) * (v3 * v3) :=
    Int.mul_nonneg (Int.mul_nonneg hg3 hd31) (int_sq_nonneg v3)
  omega
