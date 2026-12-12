-- Prove2me | solution 1 for QuantumMarginalMonogamy.three_qubit_regime_ii_positivity_lemmas
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:05:43.006746+00:00
-- url     : https://prove2.me/submissions/c28e13d1-523e-4b0f-924a-8deb2791f408

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem solution
    (s rA rB rC tau H : Int)
    (hs : 0 < s) (hrA : 0 ≤ rA)
    (hreg2 : s * rA < rB * rC)
    (hL_nonneg : 0 ≤ s ^ 2 + rA ^ 2 - rB ^ 2 - rC ^ 2)
    (htau_le : tau ≤ s ^ 2 + rA ^ 2 - rB ^ 2 - rC ^ 2)
    (htau_lt2 : tau + (s ^ 2 + rA ^ 2 - rB ^ 2 - rC ^ 2) < 4 * s ^ 2)
    (hH_nonneg : 0 ≤ H)
    (hH_eq : H ^ 2 = (s ^ 2 + rA ^ 2 - rB ^ 2 - rC ^ 2) ^ 2 - 4 * (s * rA - rB * rC) ^ 2) :
    let qA := s ^ 2 - rA ^ 2
    let qB := s ^ 2 - rB ^ 2
    let qC := s ^ 2 - rC ^ 2
    let L := qB + qC - qA
    let u8 := qA + qC - qB - tau
    let v8 := qA + qB - qC - tau
    let D8 := L - tau
    let uH := qA + qC - qB - H
    let vH := qA + qB - qC - H
    let DH := L - H
    0 < 4 * u8 * v8 + 8 * qA * D8 - 16 * rA ^ 2 * tau ∧
    4 * uH * vH - 8 * s ^ 2 * DH = 8 * rA * (rA * (H + L) + 4 * s * (rB * rC - s * rA)) ∧
    0 ≤ 4 * uH * vH - 8 * s ^ 2 * DH := by
  intro qA qB qC L u8 v8 D8 uH vH DH
  -- First lemma: value at tau = L is 16*(rB^2*rC^2 - s^2*rA^2), plus positive integral 4*(L-tau)*(4s^2 - L - tau)
  have hB_decomp :
      4 * u8 * v8 + 8 * qA * D8 - 16 * rA ^ 2 * tau
        = 16 * ((rB * rC - s * rA) * (rB * rC + s * rA))
          + 4 * ((L - tau) * (4 * s ^ 2 - (L + tau))) := by
    grind
  have hL_eq : L = s ^ 2 + rA ^ 2 - rB ^ 2 - rC ^ 2 := by grind
  have hdiff_pos : 0 < rB * rC - s * rA := by omega
  have hsum_pos : 0 < rB * rC + s * rA := by
    have : 0 ≤ s * rA := Int.mul_nonneg (by omega) hrA
    omega
  have hrc_pos : 0 < (rB * rC - s * rA) * (rB * rC + s * rA) := Int.mul_pos hdiff_pos hsum_pos
  have htail : 0 ≤ (L - tau) * (4 * s ^ 2 - (L + tau)) :=
    Int.mul_nonneg (by omega) (by omega)
  have hB_pos : 0 < 4 * u8 * v8 + 8 * qA * D8 - 16 * rA ^ 2 * tau := by omega
  -- Second lemma: exact algebraic identity for 4*uH*vH - 8*s^2*DH using hH_eq
  have hrem :
      4 * uH * vH - 8 * s ^ 2 * DH - 8 * rA * (rA * (H + L) + 4 * s * (rB * rC - s * rA))
        = 4 * (H ^ 2 - (L ^ 2 - 4 * (s * rA - rB * rC) ^ 2)) := by
    grind
  have hident : 4 * uH * vH - 8 * s ^ 2 * DH = 8 * rA * (rA * (H + L) + 4 * s * (rB * rC - s * rA)) := by
    have hzero : H ^ 2 - (L ^ 2 - 4 * (s * rA - rB * rC) ^ 2) = 0 := by grind
    omega
  have hHL : 0 ≤ rA * (H + L) := Int.mul_nonneg hrA (by omega)
  have hsdiff : 0 < s * (rB * rC - s * rA) := Int.mul_pos hs hdiff_pos
  have h4s : 4 * s * (rB * rC - s * rA) = 4 * (s * (rB * rC - s * rA)) := by grind
  have hinner : 0 ≤ rA * (H + L) + 4 * s * (rB * rC - s * rA) := by omega
  have hnonneg : 0 ≤ 8 * rA * (rA * (H + L) + 4 * s * (rB * rC - s * rA)) := by
    have : 8 * rA * (rA * (H + L) + 4 * s * (rB * rC - s * rA))
             = 8 * (rA * (rA * (H + L) + 4 * s * (rB * rC - s * rA))) := by grind
    rw [this]
    have hm : 0 ≤ rA * (rA * (H + L) + 4 * s * (rB * rC - s * rA)) := Int.mul_nonneg hrA hinner
    omega
  exact ⟨hB_pos, hident, by omega⟩
