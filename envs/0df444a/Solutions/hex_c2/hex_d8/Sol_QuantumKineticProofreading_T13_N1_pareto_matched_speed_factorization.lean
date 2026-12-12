-- Prove2me | solution 1 for QuantumKineticProofreading.T13_N1_pareto_matched_speed_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:38:59.628396+00:00
-- url     : https://prove2.me/submissions/648e477e-8d04-4a42-a1ec-bda2468af132

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem solution (f Om g gphi a : Int) :
    (2 * (Om * Om) * f * (1 + a) + a * g * (g + gphi)) *
      (4 * (Om * Om) * (f * f) + f * g * gphi + g * g) -
    (2 * (Om * Om) * (f * f) * (1 + a) + a * f * g * gphi + a * (g * g)) *
      (4 * (Om * Om) * f + g * (g + gphi)) =
    2 * (Om * Om) * f * (g * g) * (1 - a) * (1 - f) := by
  let X := 2 * (Om * Om) * f
  let Y := g * (g + gphi)
  let W := f * g * gphi + g * g
  have hA1 : 2 * (Om * Om) * f * (1 + a) + a * g * (g + gphi) = X * (1 + a) + a * Y := by
    have t : a * g * (g + gphi) = a * Y := Int.mul_assoc a g (g + gphi)
    rw [t]
  have hA2 : 4 * (Om * Om) * (f * f) + f * g * gphi + g * g = 2 * X * f + W := by
    have h4 : (4 : Int) = 2 * 2 := rfl
    have t : 4 * (Om * Om) * (f * f) = 2 * X * f := by rw [h4]; dsimp only [X]; ac_rfl
    rw [t, Int.add_assoc]
  have hB1 : 2 * (Om * Om) * (f * f) * (1 + a) + a * f * g * gphi + a * (g * g) =
      X * f * (1 + a) + a * W := by
    have t1 : 2 * (Om * Om) * (f * f) * (1 + a) = X * f * (1 + a) := by dsimp only [X]; ac_rfl
    have t2 : a * f * g * gphi = a * (f * g * gphi) := by ac_rfl
    rw [t1, t2, Int.add_assoc, ← Int.mul_add]
  have hB2 : 4 * (Om * Om) * f + g * (g + gphi) = 2 * X + Y := by
    have h4 : (4 : Int) = 2 * 2 := rfl
    have t : 4 * (Om * Om) * f = 2 * X := by rw [h4]; dsimp only [X]; ac_rfl
    rw [t]
  have hC : 2 * (Om * Om) * f * (g * g) * (1 - a) * (1 - f) = X * (g * g) * (1 - a) * (1 - f) := rfl
  have hYW : W - f * Y = (g * g) * (1 - f) := by
    dsimp only [W, Y]
    rw [Int.mul_add g g gphi, Int.mul_add f (g * g) (g * gphi), Int.mul_sub (g * g) 1 f, Int.mul_one]
    have t1 : f * (g * gphi) = f * g * gphi := by ac_rfl
    have t2 : (g * g) * f = f * (g * g) := by ac_rfl
    rw [t1, t2]; omega
  have hcore :
      (X * (1 + a) + a * Y) * (2 * X * f + W) - (X * f * (1 + a) + a * W) * (2 * X + Y) =
      X * (1 - a) * (W - f * Y) := by
    have h1 : (X * (1 + a)) * (2 * X * f) = (X * f * (1 + a)) * (2 * X) := by ac_rfl
    have h2 : (a * Y) * (2 * X * f) = 2 * (a * f * X * Y) := by ac_rfl
    have h3 : (a * W) * (2 * X) = 2 * (a * X * W) := by ac_rfl
    have h4 : (a * Y) * W = (a * W) * Y := by ac_rfl
    have h5 : (X * (1 + a)) * W = X * W + a * X * W := by
      rw [Int.mul_add X 1 a, Int.mul_one, Int.add_mul]
      have : X * a * W = a * X * W := by ac_rfl
      rw [this]
    have h6 : (X * f * (1 + a)) * Y = f * X * Y + a * f * X * Y := by
      rw [Int.mul_add (X * f) 1 a, Int.mul_one, Int.add_mul]
      have t1 : X * f * Y = f * X * Y := by ac_rfl
      have t2 : X * f * a * Y = a * f * X * Y := by ac_rfl
      rw [t1, t2]
    have h7 : X * (1 - a) * (W - f * Y) = X * W - a * X * W - f * X * Y + a * f * X * Y := by
      rw [Int.mul_sub X 1 a, Int.mul_one, Int.sub_mul, Int.mul_sub X W (f * Y), Int.mul_sub (X * a) W (f * Y)]
      have t1 : X * (f * Y) = f * X * Y := by ac_rfl
      have t2 : X * a * W = a * X * W := by ac_rfl
      have t3 : X * a * (f * Y) = a * f * X * Y := by ac_rfl
      rw [t1, t2, t3]; omega
    have hL : (X * (1 + a) + a * Y) * (2 * X * f + W) =
        (X * (1 + a)) * (2 * X * f) + (X * (1 + a)) * W + (a * Y) * (2 * X * f) + (a * Y) * W := by
      rw [Int.add_mul (X * (1 + a)) (a * Y) (2 * X * f + W),
          Int.mul_add (X * (1 + a)) (2 * X * f) W,
          Int.mul_add (a * Y) (2 * X * f) W]
      omega
    have hR : (X * f * (1 + a) + a * W) * (2 * X + Y) =
        (X * f * (1 + a)) * (2 * X) + (X * f * (1 + a)) * Y + (a * W) * (2 * X) + (a * W) * Y := by
      rw [Int.add_mul (X * f * (1 + a)) (a * W) (2 * X + Y),
          Int.mul_add (X * f * (1 + a)) (2 * X) Y,
          Int.mul_add (a * W) (2 * X) Y]
      omega
    rw [hL, hR, h1, h2, h3, h4, h5, h6, h7]
    omega
  rw [hA1, hA2, hB1, hB2, hC, hcore, hYW]
  ac_rfl
