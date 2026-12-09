-- Prove2me | solution 1 for TwistedTorusOddEven.thm1_lam0_mod_q_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:13:33.90797+00:00
-- url     : https://prove2.me/submissions/aa1b2eba-b503-4ee4-842e-1086106b18ca

import Definitions.hex_cb.hex_e8.Def_TwistedTorusOddEvenCore_8DVBVN

open TwistedTorusOddEven

theorem solution (p r : Int) :
    4 * lam0 p r + (2 * r - 2) =
      (2 * p + 1) * (2 * r * (2 * p + 1 + 2 * r) - 2) := by
  unfold lam0
  have hL : 4 * (r * (2 * p * p + 2 * p * r + 2 * p + r) - p) + (2 * r - 2) =
      8 * (p * (p * r)) + 8 * (p * (r * r)) + 8 * (p * r) + 4 * (r * r) - 4 * p + 2 * r - 2 := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_add, Int.mul_add, Int.mul_add]
    have h1 : 4 * (r * (2 * p * p)) = 8 * (p * (p * r)) := by
      calc 4 * (r * (2 * p * p)) = 4 * (2 * (p * (p * r))) := by
            congr 1
            rw [Int.mul_assoc 2 p p, Int.mul_comm r, Int.mul_assoc 2, Int.mul_comm (p * p) r,
                ← Int.mul_assoc r p p, Int.mul_comm r p, Int.mul_assoc p r p, Int.mul_comm r p]
        _ = 8 * (p * (p * r)) := by rw [← Int.mul_assoc]; rfl
    have h2 : 4 * (r * (2 * p * r)) = 8 * (p * (r * r)) := by
      calc 4 * (r * (2 * p * r)) = 4 * (2 * (p * (r * r))) := by
            congr 1
            rw [Int.mul_assoc 2 p r, Int.mul_comm r (2 * (p * r)), Int.mul_assoc 2,
                Int.mul_assoc p r r]
        _ = 8 * (p * (r * r)) := by rw [← Int.mul_assoc]; rfl
    have h3 : 4 * (r * (2 * p)) = 8 * (p * r) := by
      calc 4 * (r * (2 * p)) = 4 * (2 * (p * r)) := by
            congr 1; rw [Int.mul_comm r (2 * p), Int.mul_assoc 2 p r]
        _ = 8 * (p * r) := by rw [← Int.mul_assoc]; rfl
    rw [h1, h2, h3]
    omega
  have hR : (2 * p + 1) * (2 * r * (2 * p + 1 + 2 * r) - 2) =
      8 * (p * (p * r)) + 8 * (p * (r * r)) + 8 * (p * r) + 4 * (r * r) - 4 * p + 2 * r - 2 := by
    have hinner : 2 * r * (2 * p + 1 + 2 * r) - 2 =
        4 * (p * r) + 4 * (r * r) + 2 * r - 2 := by
      rw [Int.mul_add, Int.mul_add]
      have a1 : 2 * r * (2 * p) = 4 * (p * r) := by
        calc 2 * r * (2 * p) = 2 * (2 * (p * r)) := by
              rw [Int.mul_assoc 2 r (2 * p), Int.mul_comm r (2 * p), Int.mul_assoc 2 p r]
          _ = 4 * (p * r) := by rw [← Int.mul_assoc]; rfl
      have a2 : 2 * r * (2 * r) = 4 * (r * r) := by
        calc 2 * r * (2 * r) = 2 * (2 * (r * r)) := by
              rw [Int.mul_assoc 2 r (2 * r), Int.mul_comm r (2 * r), Int.mul_assoc 2 r r]
          _ = 4 * (r * r) := by rw [← Int.mul_assoc]; rfl
      have a3 : 2 * r * 1 = 2 * r := Int.mul_one _
      rw [a1, a2, a3]
      omega
    rw [hinner, Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_add, Int.mul_add]
    have b1 : 2 * p * (4 * (p * r)) = 8 * (p * (p * r)) := by
      calc 2 * p * (4 * (p * r)) = 2 * (4 * (p * (p * r))) := by
            rw [Int.mul_assoc 2 p, Int.mul_comm p (4 * (p * r)), Int.mul_assoc 4, Int.mul_comm (p * r) p]
        _ = 8 * (p * (p * r)) := by rw [← Int.mul_assoc]; rfl
    have b2 : 2 * p * (4 * (r * r)) = 8 * (p * (r * r)) := by
      calc 2 * p * (4 * (r * r)) = 2 * (4 * (p * (r * r))) := by
            rw [Int.mul_assoc 2 p, Int.mul_comm p (4 * (r * r)), Int.mul_assoc 4, Int.mul_comm (r * r) p]
        _ = 8 * (p * (r * r)) := by rw [← Int.mul_assoc]; rfl
    have b3 : 2 * p * (2 * r) = 4 * (p * r) := by
      calc 2 * p * (2 * r) = 2 * (2 * (p * r)) := by
            rw [Int.mul_assoc 2 p, Int.mul_comm p (2 * r), Int.mul_assoc 2 r p, Int.mul_comm r p]
        _ = 4 * (p * r) := by rw [← Int.mul_assoc]; rfl
    have b4 : 2 * p * 2 = 4 * p := by omega
    rw [b1, b2, b3, b4]
    omega
  rw [hL, hR]
