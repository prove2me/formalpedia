-- Prove2me | solution 1 for JezernikReineke2026.exponent_bound_almost
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:13:45.686567+00:00
-- url     : https://prove2.me/submissions/3986426d-0b06-483e-bafa-ae7f40edb301

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib
open JezernikReineke2026

open Module Filter Topology

theorem solution (k : ℕ) (hk : 2 ≤ k) (η : ℝ) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ n d r : ℕ, 1 ≤ d → 2 * d ≤ n → (r : ℝ) < (epsOpt k - η) * d →
      Eform k n d (d + r) ≤ -c * n := by
  have hS : (0:ℝ) ≤ (k:ℝ) ^ 2 - 2 * k + 5 := by nlinarith [sq_nonneg ((k:ℝ) - 1)]
  have hs2 : Real.sqrt ((k:ℝ) ^ 2 - 2 * k + 5) ^ 2 = (k:ℝ) ^ 2 - 2 * k + 5 := Real.sq_sqrt hS
  have hs0 : 0 ≤ Real.sqrt ((k:ℝ) ^ 2 - 2 * k + 5) := Real.sqrt_nonneg _
  have hP : epsOpt k ^ 2 - (k + 1) * epsOpt k + ((k:ℝ) - 1) = 0 := by
    unfold epsOpt; nlinarith [hs2]
  have hHat : epsHat k = (k:ℝ) + 1 - epsOpt k := rfl
  have hgap : epsHat k - epsOpt k = Real.sqrt ((k:ℝ) ^ 2 - 2 * k + 5) := by
    rw [hHat]; unfold epsOpt; ring
  have hkε : 0 ≤ (k:ℝ) - 1 - epsOpt k := by
    have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
    have : (k:ℝ) - 1 ≤ Real.sqrt ((k:ℝ) ^ 2 - 2 * k + 5) := by
      apply Real.le_sqrt_of_sq_le; nlinarith
    unfold epsOpt; linarith
  refine ⟨min (η ^ 2) η / 2, by positivity, ?_⟩
  intro n d r hd hdn hr
  have hD : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hM : (0:ℝ) ≤ (n:ℝ) - 2 * d := by
    have : ((2 * d : ℕ) : ℝ) ≤ n := by exact_mod_cast hdn
    push_cast at this; linarith
  have hR : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have key : -((k : ℝ) - 1 - epsOpt k) * d * (n - 2 * d) - Eform k n d (d + r) =
      (epsOpt k * d - r) * (epsHat k * d - r) + ((n:ℝ) - 2 * d) * (epsOpt k * d - r)
        + (d:ℝ) ^ 2 * (epsOpt k ^ 2 - (k + 1) * epsOpt k + ((k:ℝ) - 1)) := by
    rw [hHat]; unfold Eform; ring
  rw [hP, mul_zero, add_zero] at key
  have hx : η * d ≤ epsOpt k * d - r := by nlinarith
  have hy : η * d ≤ epsHat k * d - r := by nlinarith [mul_nonneg hs0 (show (0:ℝ) ≤ d by linarith)]
  have hA : 0 ≤ ((k : ℝ) - 1 - epsOpt k) * d * (n - 2 * d) :=
    mul_nonneg (mul_nonneg hkε (by linarith)) hM
  have hηd : 0 ≤ η * d := by positivity
  have hB : η ^ 2 * d ≤ (epsOpt k * d - r) * (epsHat k * d - r) := by
    have : (η * d) * (η * d) ≤ (epsOpt k * d - r) * (epsHat k * d - r) :=
      mul_le_mul hx hy hηd (by linarith)
    nlinarith [sq_nonneg η]
  have hC : η * ((n:ℝ) - 2 * d) ≤ ((n:ℝ) - 2 * d) * (epsOpt k * d - r) := by
    have e1 := mul_le_mul_of_nonneg_left hx hM
    have e2 := mul_le_mul_of_nonneg_left hD (mul_nonneg hM hη.le)
    nlinarith
  have hc1 : min (η ^ 2) η ≤ η ^ 2 := min_le_left _ _
  have hc2 : min (η ^ 2) η ≤ η := min_le_right _ _
  have hc0 : 0 ≤ min (η ^ 2) η := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hc1 (show (0:ℝ) ≤ d by linarith), mul_le_mul_of_nonneg_right hc2 hM]


