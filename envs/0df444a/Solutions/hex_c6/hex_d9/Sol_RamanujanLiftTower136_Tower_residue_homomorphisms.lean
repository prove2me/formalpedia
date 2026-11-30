-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.residue_homomorphisms
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:32:22.933133+00:00
-- url     : https://prove2.me/submissions/34d720b1-40fa-4522-8d3e-84df13ac6dfa

import Definitions.hex_0d.hex_4f.Def_RamanujanLiftTower136_Tower_Arithmetic

namespace RamanujanLiftTower136.Tower.RH136
open RamanujanLiftTower136.Tower QuadraticAlgebra

theorem root_mul {R : Type} [CommRing R] (s : R) (hs : s ^ 2 - s - 4 = 0) (a b c d : ℤ) :
    ((a : R) + b * s) * ((c : R) + d * s) =
      ((a * c + 4 * b * d : ℤ) : R) + ((a * d + b * c + b * d : ℤ) : R) * s := by
  push_cast; linear_combination (b * d : R) * hs

lemma omega_eq : omega = ⟨1/2, 1/2⟩ := by
  unfold omega r
  have h : (2 : F) ≠ 0 := by intro h; have := congrArg QuadraticAlgebra.re h; simp at this
  rw [div_eq_iff h]; ext <;> simp <;> norm_num

theorem omega_root : omega ^ 2 - omega - 4 = 0 := by
  rw [omega_eq]; ext <;> simp [pow_two] <;> norm_num

theorem eta_rho : eta = omega + 2 ∧ rho = 3 - omega ∧ eta * rho = 2 := by
  refine ⟨rfl, rfl, ?_⟩
  unfold eta rho; rw [omega_eq]; ext <;> simp <;> norm_num

theorem roots_mod_two : (0 : ZMod 2) ^ 2 - 0 - 4 = 0 ∧ (1 : ZMod 2) ^ 2 - 1 - 4 = 0 ∧
    (0 : ZMod 2) ≠ 1 := by decide

end RamanujanLiftTower136.Tower.RH136

open RamanujanLiftTower136.Tower in
theorem solution :
    (∀ (R : Type) [CommRing R] (s : R), s ^ 2 - s - 4 = 0 → ∀ a b c d : ℤ,
      ((a : R) + b * s) * ((c : R) + d * s) =
        ((a * c + 4 * b * d : ℤ) : R) + ((a * d + b * c + b * d : ℤ) : R) * s) ∧
    omega ^ 2 - omega - 4 = 0 ∧
    (eta = omega + 2 ∧ rho = 3 - omega ∧ eta * rho = 2) ∧
    ((0 : ZMod 2) ^ 2 - 0 - 4 = 0 ∧ (1 : ZMod 2) ^ 2 - 1 - 4 = 0 ∧ (0 : ZMod 2) ≠ 1) := by
  open RamanujanLiftTower136.Tower.RH136 in
  exact ⟨fun R _ s hs a b c d => root_mul s hs a b c d, omega_root, eta_rho, roots_mod_two⟩
