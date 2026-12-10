-- Prove2me | solution 1 for SinkhornTropicalCore.bipartite_column_dirichlet_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:09:36.395688+00:00
-- url     : https://prove2.me/submissions/28badc83-31f6-4363-92f4-e0fc500ab0ab

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem solution (p1 p2 x1 x2 : Int) :
    (p1 + p2) * (p1 * (x1 * x1) + p2 * (x2 * x2)) - (p1 * x1 + p2 * x2) * (p1 * x1 + p2 * x2) =
    p1 * p2 * ((x1 - x2) * (x1 - x2)) := by
  have h1 : (p1 + p2) * (p1 * (x1 * x1) + p2 * (x2 * x2)) =
            p1 * p1 * (x1 * x1) + p1 * p2 * (x1 * x1) + p1 * p2 * (x2 * x2) + p2 * p2 * (x2 * x2) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have ha : p1 * (p1 * (x1 * x1)) = p1 * p1 * (x1 * x1) := (Int.mul_assoc p1 p1 (x1 * x1)).symm
    have hb : p1 * (p2 * (x2 * x2)) = p1 * p2 * (x2 * x2) := (Int.mul_assoc p1 p2 (x2 * x2)).symm
    have hc : p2 * (p1 * (x1 * x1)) = p1 * p2 * (x1 * x1) := by
      rw [← Int.mul_assoc, Int.mul_comm p2 p1]
    have hd : p2 * (p2 * (x2 * x2)) = p2 * p2 * (x2 * x2) := (Int.mul_assoc p2 p2 (x2 * x2)).symm
    rw [ha, hb, hc, hd]; omega
  have h2 : (p1 * x1 + p2 * x2) * (p1 * x1 + p2 * x2) =
            p1 * p1 * (x1 * x1) + 2 * (p1 * p2 * (x1 * x2)) + p2 * p2 * (x2 * x2) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have ha : p1 * x1 * (p1 * x1) = p1 * p1 * (x1 * x1) := by
      rw [Int.mul_assoc, Int.mul_left_comm x1 p1 x1, ← Int.mul_assoc]
    have hb : p1 * x1 * (p2 * x2) = p1 * p2 * (x1 * x2) := by
      rw [Int.mul_assoc, Int.mul_left_comm x1 p2 x2, ← Int.mul_assoc]
    have hc : p2 * x2 * (p1 * x1) = p1 * p2 * (x1 * x2) := by
      rw [Int.mul_comm (p2 * x2) (p1 * x1), hb]
    have hd : p2 * x2 * (p2 * x2) = p2 * p2 * (x2 * x2) := by
      rw [Int.mul_assoc, Int.mul_left_comm x2 p2 x2, ← Int.mul_assoc]
    rw [ha, hb, hc, hd]; omega
  have h3 : p1 * p2 * ((x1 - x2) * (x1 - x2)) =
            p1 * p2 * (x1 * x1) - 2 * (p1 * p2 * (x1 * x2)) + p1 * p2 * (x2 * x2) := by
    have hsq : (x1 - x2) * (x1 - x2) = x1 * x1 - 2 * (x1 * x2) + x2 * x2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm x2 x1]; omega
    rw [hsq, Int.mul_add, Int.mul_sub, Int.mul_left_comm (p1 * p2) 2 (x1 * x2)]
  rw [h1, h2, h3]; omega
