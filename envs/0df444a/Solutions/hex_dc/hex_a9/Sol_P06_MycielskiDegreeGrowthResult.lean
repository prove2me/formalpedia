-- Prove2me | solution 1 for P06_MycielskiDegreeGrowthResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T13:41:55.116508+00:00
-- url     : https://prove2.me/submissions/5afe9f06-9f50-4968-8ac6-38a1b4c3e064

import Definitions.hex_45.hex_e5.Def_P06_MycielskiDegreeGrowthModel

set_option autoImplicit false

namespace MycielskiDegreeGrowth

theorem degreeBound_pos (t : Nat) : 1 ≤ degreeBound t := by
  induction t with
  | zero => decide
  | succ t ih => simp [degreeBound, degreeStep]

theorem degreeBound_closed (t : Nat) :
    4 * degreeBound t + 6 * t + 13 = 29 * 3 ^ t := by
  induction t with
  | zero => decide
  | succ t ih =>
      have hd := degreeBound_pos t
      simp only [degreeBound, degreeStep, Nat.pow_succ]
      omega

theorem vertexCount_closed (n0 t : Nat) :
    vertexCount n0 t + 1 = (n0 + 1) * 2 ^ t := by
  induction t with
  | zero => simp [vertexCount]
  | succ t ih =>
      simp only [vertexCount, Nat.pow_succ]
      calc
        2 * vertexCount n0 t + 1 + 1 = 2 * (vertexCount n0 t + 1) := by omega
        _ = 2 * ((n0 + 1) * 2 ^ t) := by rw [ih]
        _ = (n0 + 1) * (2 ^ t * 2) := by ring

theorem degreeBound_polynomial (n0 t : Nat) :
    4 * degreeBound t ≤ 29 * (vertexCount n0 t + 1) ^ 2 := by
  have hclosed := degreeBound_closed t
  have hthree : 3 ^ t ≤ 4 ^ t := Nat.pow_le_pow_left (by decide) t
  have hfour : 4 ^ t = (2 ^ t) ^ 2 := by
    calc
      4 ^ t = ((2 : Nat) ^ 2) ^ t := by rfl
      _ = 2 ^ (2 * t) := by rw [Nat.pow_mul]
      _ = 2 ^ (t * 2) := by rw [Nat.mul_comm]
      _ = (2 ^ t) ^ 2 := by rw [Nat.pow_mul]
  have hvertices : 2 ^ t ≤ vertexCount n0 t + 1 := by
    rw [vertexCount_closed]
    have hpos : 1 ≤ n0 + 1 := by omega
    calc
      _ = 1 * 2 ^ t := by simp
      _ ≤ (n0 + 1) * 2 ^ t := Nat.mul_le_mul_right _ hpos
  have hsq : (2 ^ t) ^ 2 ≤ (vertexCount n0 t + 1) ^ 2 :=
    Nat.pow_le_pow_left hvertices 2
  have hfinal : 3 ^ t ≤ (vertexCount n0 t + 1) ^ 2 := by
    rw [← hfour] at hsq
    exact hthree.trans hsq
  have hscale := Nat.mul_le_mul_left 29 hfinal
  omega

theorem degreeStep_monotone {a b q : Nat} (h : a ≤ b) :
    degreeStep a q ≤ degreeStep b q := by
  simp only [degreeStep]
  omega

theorem recurrence_sequence_le (d : Nat → Nat) (hbase : d 0 ≤ 4)
    (hstep : ∀ t, d (t + 1) ≤ degreeStep (d t) (t + 2)) :
    ∀ t, d t ≤ degreeBound t := by
  intro t
  induction t with
  | zero => exact hbase
  | succ t ih => exact (hstep t).trans (degreeStep_monotone ih)

theorem recurrence_sequence_polynomial (d : Nat → Nat) (n0 : Nat)
    (hbase : d 0 ≤ 4)
    (hstep : ∀ t, d (t + 1) ≤ degreeStep (d t) (t + 2)) :
    ∀ t, 4 * d t ≤ 29 * (vertexCount n0 t + 1) ^ 2 := by
  intro t
  exact (Nat.mul_le_mul_left 4 (recurrence_sequence_le d hbase hstep t)).trans
    (degreeBound_polynomial n0 t)

theorem P06_MycielskiDegreeGrowthResult (d : Nat → Nat) (n0 : Nat)
    (hbase : d 0 ≤ 4)
    (hstep : ∀ t, d (t + 1) ≤ degreeStep (d t) (t + 2)) :
    (∀ t, d t ≤ degreeBound t) ∧
    (∀ t, 4 * degreeBound t + 6 * t + 13 = 29 * 3 ^ t) ∧
    (∀ t, vertexCount n0 t + 1 = (n0 + 1) * 2 ^ t) ∧
    (∀ t, 4 * d t ≤ 29 * (vertexCount n0 t + 1) ^ 2) := by
  exact ⟨recurrence_sequence_le d hbase hstep,
    degreeBound_closed,
    vertexCount_closed n0,
    recurrence_sequence_polynomial d n0 hbase hstep⟩

end MycielskiDegreeGrowth

/-- The theorem is about sequences satisfying the explicit hypotheses only. -/
theorem solution (d : Nat → Nat) (n0 : Nat)
    (hbase : d 0 ≤ 4)
    (hstep : ∀ t, d (t + 1) ≤ MycielskiDegreeGrowth.degreeStep (d t) (t + 2)) :
    (∀ t, d t ≤ MycielskiDegreeGrowth.degreeBound t) ∧
    (∀ t, 4 * MycielskiDegreeGrowth.degreeBound t + 6 * t + 13 = 29 * 3 ^ t) ∧
    (∀ t, MycielskiDegreeGrowth.vertexCount n0 t + 1 = (n0 + 1) * 2 ^ t) ∧
    (∀ t, 4 * d t ≤ 29 * (MycielskiDegreeGrowth.vertexCount n0 t + 1) ^ 2) := by
  exact MycielskiDegreeGrowth.P06_MycielskiDegreeGrowthResult d n0 hbase hstep

example :
    MycielskiDegreeGrowth.degreeBound 0 = 4 ∧
    MycielskiDegreeGrowth.degreeBound 1 = 17 ∧
    MycielskiDegreeGrowth.degreeBound 2 = 59 ∧
    MycielskiDegreeGrowth.degreeBound 3 = 188 := by decide

example :
    MycielskiDegreeGrowth.vertexCount 5 0 = 5 ∧
    MycielskiDegreeGrowth.vertexCount 5 1 = 11 ∧
    MycielskiDegreeGrowth.vertexCount 5 2 = 23 ∧
    MycielskiDegreeGrowth.vertexCount 5 3 = 47 := by decide

example : ∀ t, 4 * (fun _ : Nat => 0) t ≤
    29 * (MycielskiDegreeGrowth.vertexCount 0 t + 1) ^ 2 := by
  intro t
  exact MycielskiDegreeGrowth.recurrence_sequence_polynomial
    (fun _ => 0) 0 (by decide) (by intro t; simp [MycielskiDegreeGrowth.degreeStep]) t

#check _root_.solution
#print axioms _root_.solution
