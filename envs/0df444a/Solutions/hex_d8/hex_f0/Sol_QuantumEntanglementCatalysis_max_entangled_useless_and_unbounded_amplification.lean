-- Prove2me | solution 1 for QuantumEntanglementCatalysis.max_entangled_useless_and_unbounded_amplification
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:30:48.833893+00:00
-- url     : https://prove2.me/submissions/b9c59996-7633-4cbe-94bc-8a9eef2d9371

import Theorems.hex_0a.hex_6e.Thm_QuantumEntanglementCatalysis_universal_k_ck_amplification_ceiling

open QuantumEntanglementCatalysis

theorem solution
    (k M a b E_p E_q P_num P_den : Int)
    (hk : 1 ≤ k) (hM : 1 ≤ M) (ha : 0 < a) (hsmall : 2 * M * a < b)
    (hPd : 0 < P_den) (hceil : P_num * (k * 1 * E_q) ≤ P_den * (k * E_p)) :
    P_num * E_q ≤ P_den * E_p ∧
    2 * a < b ∧
    M * (2 * a) < b := by
  have huse : P_num * E_q ≤ P_den * E_p :=
    (universal_k_ck_amplification_ceiling k 1 k E_p E_q P_num P_den (by omega) hPd hceil).2 (by grind)
  have h2a_le : 2 * a ≤ 2 * M * a := by
    have h1 : 0 ≤ (M - 1) * (2 * a) := Int.mul_nonneg (by omega) (by omega)
    have h2 : 2 * M * a - 2 * a = (M - 1) * (2 * a) := by grind
    omega
  have hcomm : M * (2 * a) = 2 * M * a := by grind
  exact ⟨huse, by omega, by omega⟩
