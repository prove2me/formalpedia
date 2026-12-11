-- Prove2me | solution 1 for MitoCristaeConfinementCert.lamellar_wiener_anisotropy_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:37:07.846606+00:00
-- url     : https://prove2.me/submissions/6cd124d0-27c9-41ea-9e4b-af590051ce98

import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2
import Theorems.hex_fc.hex_af.Thm_MitoCristaeConfinementCert_int_sq_nonneg

open MitoCristaeConfinementCert

theorem solution (p q eL eW : Int) (hp : 0 <= p) (hq : 0 <= q) :
    (p * eL + q * eW) * (q * eL + p * eW) - (p + q) * (p + q) * (eL * eW)
      = p * q * ((eL - eW) * (eL - eW)) /\
    0 <= (p * eL + q * eW) * (q * eL + p * eW) - (p + q) * (p + q) * (eL * eW) := by
  have hId : (p * eL + q * eW) * (q * eL + p * eW) - (p + q) * (p + q) * (eL * eW)
      = p * q * ((eL - eW) * (eL - eW)) := by
    have hL : (p * eL + q * eW) * (q * eL + p * eW)
        = (p * q) * (eL * eL) + (p * p + q * q) * (eL * eW) + (p * q) * (eW * eW) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul]
      have t1 : (p * eL) * (q * eL) = (p * q) * (eL * eL) := by
        calc (p * eL) * (q * eL) = p * (eL * (q * eL)) := Int.mul_assoc _ _ _
          _ = p * ((eL * q) * eL) := by rw [← Int.mul_assoc eL q eL]
          _ = p * ((q * eL) * eL) := by rw [Int.mul_comm eL q]
          _ = p * (q * (eL * eL)) := by rw [Int.mul_assoc q eL eL]
          _ = (p * q) * (eL * eL) := (Int.mul_assoc p q (eL * eL)).symm
      have t2 : (p * eL) * (p * eW) = (p * p) * (eL * eW) := by
        calc (p * eL) * (p * eW) = p * (eL * (p * eW)) := Int.mul_assoc _ _ _
          _ = p * ((eL * p) * eW) := by rw [← Int.mul_assoc eL p eW]
          _ = p * ((p * eL) * eW) := by rw [Int.mul_comm eL p]
          _ = p * (p * (eL * eW)) := by rw [Int.mul_assoc p eL eW]
          _ = (p * p) * (eL * eW) := (Int.mul_assoc p p (eL * eW)).symm
      have t3 : (q * eW) * (q * eL) = (q * q) * (eL * eW) := by
        calc (q * eW) * (q * eL) = q * (eW * (q * eL)) := Int.mul_assoc _ _ _
          _ = q * ((eW * q) * eL) := by rw [← Int.mul_assoc eW q eL]
          _ = q * ((q * eW) * eL) := by rw [Int.mul_comm eW q]
          _ = q * (q * (eW * eL)) := by rw [Int.mul_assoc q eW eL]
          _ = (q * q) * (eW * eL) := (Int.mul_assoc q q (eW * eL)).symm
          _ = (q * q) * (eL * eW) := by rw [Int.mul_comm eW eL]
      have t4 : (q * eW) * (p * eW) = (p * q) * (eW * eW) := by
        calc (q * eW) * (p * eW) = q * (eW * (p * eW)) := Int.mul_assoc _ _ _
          _ = q * ((eW * p) * eW) := by rw [← Int.mul_assoc eW p eW]
          _ = q * ((p * eW) * eW) := by rw [Int.mul_comm eW p]
          _ = q * (p * (eW * eW)) := by rw [Int.mul_assoc p eW eW]
          _ = (q * p) * (eW * eW) := (Int.mul_assoc q p (eW * eW)).symm
          _ = (p * q) * (eW * eW) := by rw [Int.mul_comm q p]
      rw [t1, t2, t3, t4]
      omega
    have hM : (p + q) * (p + q) * (eL * eW)
        = (p * p + q * q) * (eL * eW) + 2 * (p * q) * (eL * eW) := by
      have hpq : (p + q) * (p + q) = (p * p + q * q) + 2 * (p * q) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm q p]
        omega
      rw [hpq, Int.add_mul]
    have hR : p * q * ((eL - eW) * (eL - eW))
        = (p * q) * (eL * eL) - 2 * (p * q) * (eL * eW) + (p * q) * (eW * eW) := by
      have hsq : (eL - eW) * (eL - eW) = eL * eL - 2 * (eL * eW) + eW * eW := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm eW eL]
        omega
      rw [hsq, Int.mul_add, Int.mul_sub]
      have hm2 : (p * q) * (2 * (eL * eW)) = 2 * (p * q) * (eL * eW) := by
        rw [← Int.mul_assoc (p * q) 2 (eL * eW), Int.mul_comm (p * q) 2]
      rw [hm2]
    rw [hL, hM, hR]
    omega
  have hnn : 0 <= p * q * ((eL - eW) * (eL - eW)) :=
    Int.mul_nonneg (Int.mul_nonneg hp hq) (int_sq_nonneg (eL - eW))
  exact ⟨hId, by omega⟩
