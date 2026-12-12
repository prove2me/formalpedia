-- Prove2me | solution 1 for KSumFreeDilatesSharp.adaptive_bootstrap_all_class_step_alg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:24:12.894139+00:00
-- url     : https://prove2.me/submissions/5b875c1b-3614-4c3e-8df6-9927428e619f

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem solution
    (k p q nX nY nXj nYj Ct Ct1 : Int)
    (_hk : 3 ≤ k) (hq : 0 < q) (hp_lo : 2 * q ≤ p) (_hp_hi : p ≤ k * q)
    (_hX : 1 ≤ nX) (hCt : 2 ≤ Ct)
    (hCt1_2 : 2 * Ct ≤ Ct1) (_hCt1_kk : k * (k - 1) ≤ Ct1) :
    -- (1) General 2-call adaptive step: alpha = q/(p+q), new coeff = p/q + q/(p+q) = (p^2 + p*q + q^2)/(q*(p+q))
    -- Case 3 (small class (p+q)*nXj <= q*nX):
    (((p + q) * nXj ≤ q * nX →
      q * (p + q) * (nX + nYj - 1) + (p + q) * (p * (nX - nXj) + q * (nY - nYj) - q * Ct)
        ≥ (p * (p + q) + q * q) * nX + q * (p + q) * nY - q * (p + q) * Ct1) ∧
    -- Case 4a (2-call non-FD with min_w |X_w| >= q/(p+q) * |X|):
     ((p + q) * (p * nXj + q * nYj - q * Ct) + q * q * nX
        + (p + q) * (p * (nX - nXj) + q * (nY - nYj) - q * Ct)
        ≥ (p * (p + q) + q * q) * nX + q * (p + q) * nY - q * (p + q) * Ct1)) ∧
    -- (2) All-class k=4 jump dominance for 2 <= c = p/q <= 4:
    --     min(2, 5 - c) <= min(2, 5 - c, 3, 6 - c, 9 - 2c)
    (p ≤ 4 * q →
      (5 * q - p ≤ 6 * q - p ∧ 5 * q - p ≤ 9 * q - 2 * p)) := by
  have hpq_pos : 0 < p + q := by omega
  have hqpq_pos : 0 < q * (p + q) := Int.mul_pos hq hpq_pos
  have hCt1_ge_1 : Ct + 1 ≤ Ct1 := by omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hsmall
    have hp0 : 0 ≤ p := by omega
    have hmul : p * ((p + q) * nXj) ≤ p * (q * nX) := Int.mul_le_mul_of_nonneg_left hsmall hp0
    have hdiff :
        q * (p + q) * (nX + nYj - 1) + (p + q) * (p * (nX - nXj) + q * (nY - nYj) - q * Ct)
        - ((p * (p + q) + q * q) * nX + q * (p + q) * nY - q * (p + q) * Ct1)
        = (p * (q * nX) - p * ((p + q) * nXj)) + q * (p + q) * (Ct1 - Ct - 1) := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_one]
      have a1 : p * (p * nX) = p * p * nX := by ac_rfl
      have a2 : q * (p * nX) = p * q * nX := by ac_rfl
      have a3 : q * p * nX = p * q * nX := by ac_rfl
      have a4 : p * (q * nX) = p * q * nX := by ac_rfl
      have a5 : q * (p * nXj) = p * (q * nXj) := by ac_rfl
      have a6 : p * (q * nY) = q * p * nY := by ac_rfl
      have a7 : q * (q * nY) = q * q * nY := by ac_rfl
      have a8 : p * (q * nYj) = q * p * nYj := by ac_rfl
      have a9 : q * (q * nYj) = q * q * nYj := by ac_rfl
      have a10 : p * (q * Ct) = q * p * Ct := by ac_rfl
      have a11 : q * (q * Ct) = q * q * Ct := by ac_rfl
      rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega
    have hcc : 0 ≤ q * (p + q) * (Ct1 - Ct - 1) := Int.mul_nonneg (by omega) (by omega)
    omega
  · have hdiff :
        (p + q) * (p * nXj + q * nYj - q * Ct) + q * q * nX
        + (p + q) * (p * (nX - nXj) + q * (nY - nYj) - q * Ct)
        - ((p * (p + q) + q * q) * nX + q * (p + q) * nY - q * (p + q) * Ct1)
        = q * (p + q) * (Ct1 - 2 * Ct) := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_sub]
      have b1 : p * (p * nX) = p * p * nX := by ac_rfl
      have b2 : q * (p * nX) = p * q * nX := by ac_rfl
      have b3 : p * (q * nY) = q * p * nY := by ac_rfl
      have b4 : q * (q * nY) = q * q * nY := by ac_rfl
      have b5 : p * (q * Ct) = q * p * Ct := by ac_rfl
      have b6 : q * (q * Ct) = q * q * Ct := by ac_rfl
      have b7 : q * p * (2 * Ct) = 2 * (q * p * Ct) := by ac_rfl
      have b8 : q * q * (2 * Ct) = 2 * (q * q * Ct) := by ac_rfl
      rw [b1, b2, b3, b4, b5, b6, b7, b8]; omega
    have hcc : 0 ≤ q * (p + q) * (Ct1 - 2 * Ct) := Int.mul_nonneg (by omega) (by omega)
    omega
  · intro hp4; exact ⟨by omega, by omega⟩
