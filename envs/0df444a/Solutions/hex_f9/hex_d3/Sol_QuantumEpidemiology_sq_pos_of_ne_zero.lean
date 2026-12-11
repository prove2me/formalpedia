-- Prove2me | solution 1 for QuantumEpidemiology.sq_pos_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:21:09.455515+00:00
-- url     : https://prove2.me/submissions/5ab4cf34-5634-451e-8071-f8260a7dfe0e

theorem solution (x : Int) (hx : x ≠ 0) : 0 < x * x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact absurd rfl hx
    | succ k =>
      have h : Int.ofNat (k + 1) * Int.ofNat (k + 1) = ((k + 1) * (k + 1) : Nat) := rfl
      rw [h]
      have hp : 0 < (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
      exact Int.natCast_pos.mpr hp
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = ((n + 1) * (n + 1) : Nat) := rfl
    rw [h]
    have hp : 0 < (n + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
    exact Int.natCast_pos.mpr hp
