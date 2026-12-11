-- Prove2me | solution 1 for MitoCristaeConfinementCert.unimodular_transfer_matrix_mul_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:38:47.810657+00:00
-- url     : https://prove2.me/submissions/249f3683-fe38-46e3-84a1-71076b8eb5a4

import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2

open MitoCristaeConfinementCert

theorem solution (a1 b1 c1 d1 a2 b2 c2 d2 : Int)
    (h1 : a1 * d1 - b1 * c1 = 1) (h2 : a2 * d2 - b2 * c2 = 1) :
    (a1 * a2 + b1 * c2) * (c1 * b2 + d1 * d2) - (a1 * b2 + b1 * d2) * (c1 * a2 + d1 * c2) = 1 := by
  have hDet :
      (a1 * a2 + b1 * c2) * (c1 * b2 + d1 * d2) - (a1 * b2 + b1 * d2) * (c1 * a2 + d1 * c2)
        = (a1 * d1 - b1 * c1) * (a2 * d2 - b2 * c2) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add,
        Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : (a1 * a2) * (c1 * b2) = (a1 * b2) * (c1 * a2) := by
      calc (a1 * a2) * (c1 * b2) = a1 * (a2 * (c1 * b2)) := Int.mul_assoc _ _ _
        _ = a1 * ((a2 * c1) * b2) := by rw [← Int.mul_assoc a2 c1 b2]
        _ = a1 * ((c1 * a2) * b2) := by rw [Int.mul_comm a2 c1]
        _ = a1 * (b2 * (c1 * a2)) := by rw [Int.mul_comm (c1 * a2) b2]
        _ = (a1 * b2) * (c1 * a2) := (Int.mul_assoc a1 b2 (c1 * a2)).symm
    have e2 : (b1 * c2) * (d1 * d2) = (b1 * d2) * (d1 * c2) := by
      calc (b1 * c2) * (d1 * d2) = b1 * (c2 * (d1 * d2)) := Int.mul_assoc _ _ _
        _ = b1 * ((c2 * d1) * d2) := by rw [← Int.mul_assoc c2 d1 d2]
        _ = b1 * ((d1 * c2) * d2) := by rw [Int.mul_comm c2 d1]
        _ = b1 * (d2 * (d1 * c2)) := by rw [Int.mul_comm (d1 * c2) d2]
        _ = (b1 * d2) * (d1 * c2) := (Int.mul_assoc b1 d2 (d1 * c2)).symm
    have e3 : (a1 * a2) * (d1 * d2) = (a1 * d1) * (a2 * d2) := by
      calc (a1 * a2) * (d1 * d2) = a1 * (a2 * (d1 * d2)) := Int.mul_assoc _ _ _
        _ = a1 * ((a2 * d1) * d2) := by rw [← Int.mul_assoc a2 d1 d2]
        _ = a1 * ((d1 * a2) * d2) := by rw [Int.mul_comm a2 d1]
        _ = a1 * (d1 * (a2 * d2)) := by rw [Int.mul_assoc d1 a2 d2]
        _ = (a1 * d1) * (a2 * d2) := (Int.mul_assoc a1 d1 (a2 * d2)).symm
    have e4 : (b1 * c2) * (c1 * b2) = (b1 * c1) * (b2 * c2) := by
      calc (b1 * c2) * (c1 * b2) = b1 * (c2 * (c1 * b2)) := Int.mul_assoc _ _ _
        _ = b1 * ((c2 * c1) * b2) := by rw [← Int.mul_assoc c2 c1 b2]
        _ = b1 * ((c1 * c2) * b2) := by rw [Int.mul_comm c2 c1]
        _ = b1 * (c1 * (c2 * b2)) := by rw [Int.mul_assoc c1 c2 b2]
        _ = b1 * (c1 * (b2 * c2)) := by rw [Int.mul_comm c2 b2]
        _ = (b1 * c1) * (b2 * c2) := (Int.mul_assoc b1 c1 (b2 * c2)).symm
    have e5 : (a1 * b2) * (d1 * c2) = (a1 * d1) * (b2 * c2) := by
      calc (a1 * b2) * (d1 * c2) = a1 * (b2 * (d1 * c2)) := Int.mul_assoc _ _ _
        _ = a1 * ((b2 * d1) * c2) := by rw [← Int.mul_assoc b2 d1 c2]
        _ = a1 * ((d1 * b2) * c2) := by rw [Int.mul_comm b2 d1]
        _ = a1 * (d1 * (b2 * c2)) := by rw [Int.mul_assoc d1 b2 c2]
        _ = (a1 * d1) * (b2 * c2) := (Int.mul_assoc a1 d1 (b2 * c2)).symm
    have e6 : (b1 * d2) * (c1 * a2) = (b1 * c1) * (a2 * d2) := by
      calc (b1 * d2) * (c1 * a2) = b1 * (d2 * (c1 * a2)) := Int.mul_assoc _ _ _
        _ = b1 * ((d2 * c1) * a2) := by rw [← Int.mul_assoc d2 c1 a2]
        _ = b1 * ((c1 * d2) * a2) := by rw [Int.mul_comm d2 c1]
        _ = b1 * (c1 * (d2 * a2)) := by rw [Int.mul_assoc c1 d2 a2]
        _ = b1 * (c1 * (a2 * d2)) := by rw [Int.mul_comm d2 a2]
        _ = (b1 * c1) * (a2 * d2) := (Int.mul_assoc b1 c1 (a2 * d2)).symm
    rw [e1, e2, e3, e4, e5, e6]
    omega
  rw [hDet, h1, h2]
  rfl
