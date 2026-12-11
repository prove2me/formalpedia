-- Prove2me | solution 1 for MitoCristaeConfinementCert.cheb_pell_invariant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:39:55.585456+00:00
-- url     : https://prove2.me/submissions/909c9327-a059-40c0-b1dd-8fd8cf469aa3

import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2

open MitoCristaeConfinementCert

theorem solution (x D : Int) :
    ∀ n, let p := chebStep x D n
         p.1 * p.1 + (D * D - x * x) * (p.2 * p.2) = powInt D n * powInt D n
  | 0 => by simp [chebStep, powInt]
  | n + 1 => by
    have ih := solution x D n
    simp only [chebStep, powInt] at ih ⊢
    let tn := (chebStep x D n).1
    let um := (chebStep x D n).2
    let q := D * D - x * x
    change (x * tn - q * um) * (x * tn - q * um) + q * ((tn + x * um) * (tn + x * um))
        = (D * powInt D n) * (D * powInt D n)
    have hAlg : (x * tn - q * um) * (x * tn - q * um) + q * ((tn + x * um) * (tn + x * um))
        = (D * D) * (tn * tn + q * (um * um)) := by
      have hA : (x * tn - q * um) * (x * tn - q * um)
          = (x * x) * (tn * tn) - 2 * ((x * q) * (tn * um)) + (q * q) * (um * um) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have a1 : (x * tn) * (x * tn) = (x * x) * (tn * tn) := by
          calc (x * tn) * (x * tn) = x * (tn * (x * tn)) := Int.mul_assoc _ _ _
            _ = x * ((tn * x) * tn) := by rw [← Int.mul_assoc tn x tn]
            _ = x * ((x * tn) * tn) := by rw [Int.mul_comm tn x]
            _ = x * (x * (tn * tn)) := by rw [Int.mul_assoc x tn tn]
            _ = (x * x) * (tn * tn) := (Int.mul_assoc x x (tn * tn)).symm
        have a2 : (q * um) * (q * um) = (q * q) * (um * um) := by
          calc (q * um) * (q * um) = q * (um * (q * um)) := Int.mul_assoc _ _ _
            _ = q * ((um * q) * um) := by rw [← Int.mul_assoc um q um]
            _ = q * ((q * um) * um) := by rw [Int.mul_comm um q]
            _ = q * (q * (um * um)) := by rw [Int.mul_assoc q um um]
            _ = (q * q) * (um * um) := (Int.mul_assoc q q (um * um)).symm
        have a3 : (x * tn) * (q * um) = (x * q) * (tn * um) := by
          calc (x * tn) * (q * um) = x * (tn * (q * um)) := Int.mul_assoc _ _ _
            _ = x * ((tn * q) * um) := by rw [← Int.mul_assoc tn q um]
            _ = x * ((q * tn) * um) := by rw [Int.mul_comm tn q]
            _ = x * (q * (tn * um)) := by rw [Int.mul_assoc q tn um]
            _ = (x * q) * (tn * um) := (Int.mul_assoc x q (tn * um)).symm
        have a4 : (q * um) * (x * tn) = (x * q) * (tn * um) := by
          rw [Int.mul_comm (q * um) (x * tn), a3]
        rw [a1, a2, a3, a4]
        omega
      have hB : q * ((tn + x * um) * (tn + x * um))
          = q * (tn * tn) + 2 * ((x * q) * (tn * um)) + (q * (x * x)) * (um * um) := by
        have hsq : (tn + x * um) * (tn + x * um)
            = tn * tn + 2 * (x * (tn * um)) + (x * x) * (um * um) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add]
          have b1 : tn * (x * um) = x * (tn * um) := by
            rw [← Int.mul_assoc tn x um, Int.mul_comm tn x, Int.mul_assoc x tn um]
          have b2 : (x * um) * tn = x * (tn * um) := by
            rw [Int.mul_comm (x * um) tn, b1]
          have b3 : (x * um) * (x * um) = (x * x) * (um * um) := by
            calc (x * um) * (x * um) = x * (um * (x * um)) := Int.mul_assoc _ _ _
              _ = x * ((um * x) * um) := by rw [← Int.mul_assoc um x um]
              _ = x * ((x * um) * um) := by rw [Int.mul_comm um x]
              _ = x * (x * (um * um)) := by rw [Int.mul_assoc x um um]
              _ = (x * x) * (um * um) := (Int.mul_assoc x x (um * um)).symm
          rw [b1, b2, b3]
          omega
        rw [hsq, Int.mul_add, Int.mul_add]
        have b4 : q * (2 * (x * (tn * um))) = 2 * ((x * q) * (tn * um)) := by
          calc q * (2 * (x * (tn * um))) = (q * 2) * (x * (tn * um)) := (Int.mul_assoc _ _ _).symm
            _ = (2 * q) * (x * (tn * um)) := by rw [Int.mul_comm q 2]
            _ = 2 * (q * (x * (tn * um))) := Int.mul_assoc 2 q _
            _ = 2 * ((q * x) * (tn * um)) := by rw [← Int.mul_assoc q x (tn * um)]
            _ = 2 * ((x * q) * (tn * um)) := by rw [Int.mul_comm q x]
        have b5 : q * ((x * x) * (um * um)) = (q * (x * x)) * (um * um) := (Int.mul_assoc q (x * x) (um * um)).symm
        rw [b4, b5]
      have hD2 : x * x + q = D * D := by omega
      have hC1 : (x * x) * (tn * tn) + q * (tn * tn) = (D * D) * (tn * tn) := by
        rw [← Int.add_mul, hD2]
      have hC2 : (q * q) * (um * um) + (q * (x * x)) * (um * um) = (D * D) * (q * (um * um)) := by
        have hqsum : q * q + q * (x * x) = (D * D) * q := by
          rw [← Int.mul_add, Int.add_comm q (x * x), hD2, Int.mul_comm q (D * D)]
        rw [← Int.add_mul, hqsum, Int.mul_assoc (D * D) q (um * um)]
      rw [hA, hB, Int.mul_add]
      omega
    have hPow : (D * powInt D n) * (D * powInt D n) = (D * D) * (powInt D n * powInt D n) := by
      calc (D * powInt D n) * (D * powInt D n)
          = D * (powInt D n * (D * powInt D n)) := Int.mul_assoc _ _ _
        _ = D * ((powInt D n * D) * powInt D n) := by rw [← Int.mul_assoc (powInt D n) D (powInt D n)]
        _ = D * ((D * powInt D n) * powInt D n) := by rw [Int.mul_comm (powInt D n) D]
        _ = D * (D * (powInt D n * powInt D n)) := by rw [Int.mul_assoc D (powInt D n) (powInt D n)]
        _ = (D * D) * (powInt D n * powInt D n) := (Int.mul_assoc D D _).symm
    rw [hAlg, ih, hPow]
