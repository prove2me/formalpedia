-- Prove2me | solution 1 for PolyMasterEqCore.critical_double_root_secular_mode
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:03:53.247129+00:00
-- url     : https://prove2.me/submissions/a6f766a0-48d2-4da1-b738-539d0a7ae639

import Definitions.hex_64.hex_ee.Def_PolyMasterEqCore_9SRBQA

open PolyMasterEqCore

theorem solution (r : Int) (t : Nat) :
    applyPoly [r * r, -2 * r, 1] (fun n => (n : Int) * ipow r n) t = 0 := by
  change (r * r) * ((t : Int) * ipow r t) +
         ((-2 * r) * (((t + 1 : Nat) : Int) * ipow r (t + 1)) +
          (1 * (((t + 1 + 1 : Nat) : Int) * ipow r (t + 1 + 1)) + 0)) = 0
  have hp1 : ipow r (t + 1) = r * ipow r t := rfl
  have hp2 : ipow r (t + 1 + 1) = r * (r * ipow r t) := rfl
  have ht1 : ((t + 1 : Nat) : Int) = (t : Int) + 1 := by omega
  have ht2 : ((t + 1 + 1 : Nat) : Int) = (t : Int) + 2 := by omega
  rw [hp1, hp2, ht1, ht2]
  have hmain : ∀ T P : Int,
      (r * r) * (T * P) + ((-2 * r) * ((T + 1) * (r * P)) + (1 * ((T + 2) * (r * (r * P))) + 0)) = 0 := by
    intro T P
    have a1 : (r * r) * (T * P) = T * (r * (r * P)) := by
      calc (r * r) * (T * P) = ((r * r) * T) * P := (Int.mul_assoc _ _ _).symm
        _ = (T * (r * r)) * P := by rw [Int.mul_comm (r * r) T]
        _ = T * ((r * r) * P) := Int.mul_assoc T (r * r) P
        _ = T * (r * (r * P)) := by rw [Int.mul_assoc r r P]
    have a2 : (-2 * r) * ((T + 1) * (r * P)) = -(2 * (T * (r * (r * P)))) - 2 * (r * (r * P)) := by
      rw [Int.add_mul, Int.one_mul, Int.mul_add]
      have u1 : (-2 * r) * (T * (r * P)) = -(2 * (T * (r * (r * P)))) := by
        have h : (-2 * r) * (T * (r * P)) = (-2) * (T * (r * (r * P))) := by
          calc (-2 * r) * (T * (r * P)) = (-2) * (r * (T * (r * P))) := Int.mul_assoc (-2) r _
            _ = (-2) * ((r * T) * (r * P)) := by rw [Int.mul_assoc r T (r * P)]
            _ = (-2) * ((T * r) * (r * P)) := by rw [Int.mul_comm r T]
            _ = (-2) * (T * (r * (r * P))) := by rw [Int.mul_assoc T r (r * P)]
        rw [h]; omega
      have u2 : (-2 * r) * (r * P) = -(2 * (r * (r * P))) := by
        have h : (-2 * r) * (r * P) = (-2) * (r * (r * P)) := Int.mul_assoc (-2) r (r * P)
        rw [h]; omega
      rw [u1, u2]; omega
    have a3 : 1 * ((T + 2) * (r * (r * P))) = T * (r * (r * P)) + 2 * (r * (r * P)) := by
      rw [Int.one_mul, Int.add_mul]
    rw [a1, a2, a3]; omega
  exact hmain (t : Int) (ipow r t)
