-- Prove2me | solution 1 for ParityPackingRigidityCore.thm_clique_bound_t_ge_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T21:29:17.419876+00:00
-- url     : https://prove2.me/submissions/c4128a9c-97bb-486c-b70f-eac762084630

import Definitions.hex_e7.hex_b3.Def_ParityPackingRigidityCore_9F19NQ

open ParityPackingRigidityCore

theorem solution (t E D k : Nat)
    (hD : 1 ≤ D)
    (hD3 : t * E ≤ D * D * D)
    (hk : 6 * (D * D) * k ≤ 3 * (t * E) * (D * D * D) + (t * E) * (t * E)) :
    3 * k ≤ 2 * (t * E) * D := by
  have hsq : (t * E) * (t * E) ≤ (t * E) * (D * D * D) := Nat.mul_le_mul_left (t * E) hD3
  have h4 : 6 * (D * D) * k ≤ 4 * (t * E) * (D * D * D) := by
    have h1 : 3 * (t * E) * (D * D * D) + (t * E) * (D * D * D) = 4 * (t * E) * (D * D * D) := by
      have ha : 3 * (t * E) * (D * D * D) = 3 * ((t * E) * (D * D * D)) := Nat.mul_assoc 3 (t * E) (D * D * D)
      have hb : 4 * (t * E) * (D * D * D) = 4 * ((t * E) * (D * D * D)) := Nat.mul_assoc 4 (t * E) (D * D * D)
      omega
    omega
  have hcancel : (D * D) * (6 * k) ≤ (D * D) * (4 * (t * E) * D) := by
    have hl : (D * D) * (6 * k) = 6 * (D * D) * k := by
      calc (D * D) * (6 * k) = 6 * ((D * D) * k) := Nat.mul_left_comm (D * D) 6 k
        _ = 6 * (D * D) * k := (Nat.mul_assoc 6 (D * D) k).symm
    have hr : (D * D) * (4 * (t * E) * D) = 4 * (t * E) * (D * D * D) := by
      calc (D * D) * (4 * (t * E) * D) = 4 * (t * E) * ((D * D) * D) := by
            rw [Nat.mul_comm (D * D), Nat.mul_assoc (4 * (t * E)) D (D * D), Nat.mul_comm D (D * D)]
        _ = 4 * (t * E) * (D * D * D) := rfl
    rw [hl, hr]
    exact h4
  have hD2 : 0 < D * D := Nat.mul_pos hD hD
  have h6 : 6 * k ≤ 4 * (t * E) * D := Nat.le_of_mul_le_mul_left hcancel hD2
  have h2eq : 4 * (t * E) * D = 2 * (2 * (t * E) * D) := by
    rw [Nat.mul_assoc 4 (t * E) D, Nat.mul_assoc 2 (t * E) D, ← Nat.mul_assoc 2 2 ((t * E) * D)]
  omega
