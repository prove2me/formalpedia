-- Prove2me | solution 1 for IsingPottsLadderV4.os_multitime_gns_nullspace_iff
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:43:24.258026+00:00
-- url     : https://prove2.me/submissions/a9b0a3b2-55d7-47bd-ae16-4ad88bb2b06a

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution (Wplus F : Bool → Nat → Int) (M : Nat) :
    osPairing Wplus F F M = 0 ↔
    (osBoundaryProj Wplus F M false = 0 ∧ osBoundaryProj Wplus F M true = 0) := by
  have scale (c : Int) (h : Nat → Int) (k : Nat) :
      sumFin (fun j => c * h j) k = c * sumFin h k := by
    induction k with
    | zero => exact (Int.mul_zero c).symm
    | succ k ih => rw [sumFin, sumFin, ih, Int.mul_add]
  have factor (f g : Nat → Int) (m : Nat) :
      sumFin (fun i => sumFin (fun j => f i * g j) m) m = sumFin f m * sumFin g m := by
    have rows : (fun i => sumFin (fun j => f i * g j) m) = (fun i => sumFin g m * f i) := by
      funext i
      exact (scale (f i) g m).trans (Int.mul_comm _ _)
    rw [rows, scale, Int.mul_comm]
  have square (a : Int) : 0 ≤ a * a := by
    by_cases h : 0 ≤ a
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have vanishes (a b : Int) : a * a + b * b = 0 ↔ a = 0 ∧ b = 0 := by
    constructor
    · intro hab
      have ha := square a
      have hb := square b
      have ha0 : a * a = 0 := by omega
      have hb0 : b * b = 0 := by omega
      exact ⟨(Int.mul_eq_zero.mp ha0).elim id id, (Int.mul_eq_zero.mp hb0).elim id id⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  unfold osPairing osBoundaryProj
  rw [factor, factor]
  exact vanishes _ _
