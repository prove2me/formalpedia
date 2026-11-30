-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.parallel_weight_scalar_invariance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:27:10.511384+00:00
-- url     : https://prove2.me/submissions/d79104cb-2a5f-4d10-ad60-9d1b48b2c3b7

import Mathlib

namespace RLT136WS

theorem mobius_scalar (l a b c e z : ℂ) (hl : l ≠ 0) (hd : c * z + e ≠ 0) :
    (l * a * z + l * b) / (l * c * z + l * e) = (a * z + b) / (c * z + e) := by
  rw [show l * a * z + l * b = l * (a * z + b) by ring, show l * c * z + l * e = l * (c * z + e) by ring,
    mul_div_mul_left _ _ hl]

theorem det_scalar (u : ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g.det = u ^ 2) (hu : u ≠ 0) :
    (u⁻¹ • g).det = 1 := by
  rw [Matrix.det_smul, Fintype.card_fin, hg]; field_simp

theorem factor_invariant (u1 u2 X Y : ℂ) (hu : u1 * u2 = 1 ∨ u1 * u2 = -1) :
    (u1⁻¹ * X) ^ 2 * (u2⁻¹ * Y) ^ 2 = X ^ 2 * Y ^ 2 := by
  have h2 : (u1 * u2) ^ 2 = 1 := by rcases hu with h | h <;> rw [h] <;> norm_num
  have h1 : u1 ≠ 0 := by rintro rfl; simp at h2
  have h3 : u2 ≠ 0 := by rintro rfl; simp at h2
  field_simp
  linear_combination (-(X ^ 2 * Y ^ 2)) * h2

end RLT136WS

theorem solution :
    (∀ (l a b c e z : ℂ), l ≠ 0 → c * z + e ≠ 0 →
      (l * a * z + l * b) / (l * c * z + l * e) = (a * z + b) / (c * z + e)) ∧
    (∀ (u : ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ), g.det = u ^ 2 → u ≠ 0 → (u⁻¹ • g).det = 1) ∧
    (∀ (u1 u2 X Y : ℂ), (u1 * u2 = 1 ∨ u1 * u2 = -1) →
      (u1⁻¹ * X) ^ 2 * (u2⁻¹ * Y) ^ 2 = X ^ 2 * Y ^ 2) :=
  ⟨RLT136WS.mobius_scalar, RLT136WS.det_scalar, RLT136WS.factor_invariant⟩
