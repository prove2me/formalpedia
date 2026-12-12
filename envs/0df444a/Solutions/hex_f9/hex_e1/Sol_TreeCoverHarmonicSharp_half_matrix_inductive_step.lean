-- Prove2me | solution 1 for TreeCoverHarmonicSharp.half_matrix_inductive_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:09:05.667872+00:00
-- url     : https://prove2.me/submissions/47e85448-636f-4988-b768-2fa802ef2e41

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9
import Theorems.hex_a0.hex_f4.Thm_TreeCoverHarmonicSharp_nat_sq_le_imp_le

open TreeCoverHarmonicSharp

theorem solution (k a b : Nat) (hk : 494 ≤ k)
    (ha : a * a ≤ 25 * ((k + 1) / 2))
    (hb : (b - 1) * (b - 1) + 3 ≤ 4 * (k / 2)) :
    (a + b) * (a + b) ≤ 25 * k := by
  have ha2 : 2 * (a * a) ≤ 25 * (k + 1) := by
    have hmul : 2 * (a * a) ≤ 2 * (25 * ((k + 1) / 2)) := Nat.mul_le_mul_left 2 ha
    omega
  have ha_sq : (1000 * a) * (1000 * a) ≤ (3540 * 3540) * k := by
    have h1 : (1000 * a) * (1000 * a) = 500000 * (2 * (a * a)) := by
      have : (1000 * a) * (1000 * a) = 1000000 * (a * a) := by
        rw [Nat.mul_assoc, Nat.mul_comm a (1000 * a), Nat.mul_assoc]
        omega
      omega
    have h2 : 500000 * (2 * (a * a)) ≤ 500000 * (25 * (k + 1)) := Nat.mul_le_mul_left 500000 ha2
    have h3 : 500000 * (25 * (k + 1)) ≤ 3540 * 3540 * k := by omega
    exact Nat.le_trans (by rw [h1]; exact h2) h3
  have hb2 : (b - 1) * (b - 1) ≤ 2 * k := by omega
  have hb_sq : (1000 * (b - 1)) * (1000 * (b - 1)) ≤ (1415 * 1415) * k := by
    have h1 : (1000 * (b - 1)) * (1000 * (b - 1)) = 1000000 * ((b - 1) * (b - 1)) := by
      rw [Nat.mul_assoc, Nat.mul_comm (b - 1) (1000 * (b - 1)), Nat.mul_assoc]
      omega
    have h2 : 1000000 * ((b - 1) * (b - 1)) ≤ 1000000 * (2 * k) := Nat.mul_le_mul_left 1000000 hb2
    have h3 : 1000000 * (2 * k) ≤ 1415 * 1415 * k := by omega
    exact Nat.le_trans (by rw [h1]; exact h2) h3
  have h1_sq : 1000 * 1000 ≤ (45 * 45) * k := by omega
  have prod_bound : ∀ X Y P Q : Nat, X * X ≤ P * P * k → Y * Y ≤ Q * Q * k → X * Y ≤ P * Q * k := by
    intro X Y P Q hX hY
    apply nat_sq_le_imp_le
    have hlhs : (X * Y) * (X * Y) = (X * X) * (Y * Y) := by
      rw [Nat.mul_assoc X Y (X * Y), Nat.mul_left_comm Y X Y, ← Nat.mul_assoc X X (Y * Y)]
    have hrhs : (P * Q * k) * (P * Q * k) = (P * P * k) * (Q * Q * k) := by
      have e2 : (P * Q) * (P * Q) = (P * P) * (Q * Q) := by
        rw [Nat.mul_assoc P Q (P * Q), Nat.mul_left_comm Q P Q, ← Nat.mul_assoc P P (Q * Q)]
      have e1 : (P * Q * k) * (P * Q * k) = ((P * Q) * (P * Q)) * (k * k) := by
        rw [Nat.mul_assoc (P * Q) k (P * Q * k), Nat.mul_left_comm k (P * Q) k, ← Nat.mul_assoc (P * Q) (P * Q) (k * k)]
      have e3 : (P * P * k) * (Q * Q * k) = ((P * P) * (Q * Q)) * (k * k) := by
        rw [Nat.mul_assoc (P * P) k (Q * Q * k), Nat.mul_left_comm k (Q * Q) k, ← Nat.mul_assoc (P * P) (Q * Q) (k * k)]
      rw [e1, e2, e3]
    rw [hlhs, hrhs]
    exact Nat.mul_le_mul hX hY
  let X := 1000 * a
  let Y := 1000 * (b - 1)
  let Z := 1000
  have hXY : X * Y ≤ 3540 * 1415 * k := prod_bound X Y 3540 1415 ha_sq hb_sq
  have hXZ : X * Z ≤ 3540 * 45 * k := prod_bound X Z 3540 45 ha_sq h1_sq
  have hYZ : Y * Z ≤ 1415 * 45 * k := prod_bound Y Z 1415 45 hb_sq h1_sq
  have hsum_sq : (X + Y + Z) * (X + Y + Z) ≤ 5000 * 5000 * k := by
    have hexp : (X + Y + Z) * (X + Y + Z) =
        X * X + Y * Y + Z * Z + 2 * (X * Y) + 2 * (X * Z) + 2 * (Y * Z) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
          Nat.mul_add, Nat.mul_add]
      have c1 : Y * X = X * Y := Nat.mul_comm Y X
      have c2 : Z * X = X * Z := Nat.mul_comm Z X
      have c3 : Z * Y = Y * Z := Nat.mul_comm Z Y
      omega
    rw [hexp]
    have hX2 : X * X ≤ 3540 * 3540 * k := ha_sq
    have hY2 : Y * Y ≤ 1415 * 1415 * k := hb_sq
    have hZ2 : Z * Z ≤ 45 * 45 * k := h1_sq
    omega
  have hab : 1000 * (a + b) ≤ X + Y + Z := by omega
  have hfin : (1000 * (a + b)) * (1000 * (a + b)) ≤ 5000 * 5000 * k :=
    Nat.le_trans (Nat.mul_le_mul hab hab) hsum_sq
  have hscale : (1000 * (a + b)) * (1000 * (a + b)) = 1000000 * ((a + b) * (a + b)) := by
    rw [Nat.mul_assoc, Nat.mul_comm (a + b) (1000 * (a + b)), Nat.mul_assoc]
    omega
  have hscaleR : 5000 * 5000 * k = 1000000 * (25 * k) := by omega
  rw [hscale, hscaleR] at hfin
  exact Nat.le_of_mul_le_mul_left hfin (by omega)
