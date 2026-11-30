-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.pauli_measurement_projections
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:14:14.976033+00:00
-- url     : https://prove2.me/submissions/e092c1fd-0d51-4454-9507-4da9ef6c8842

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Theorems.hex_2b.hex_1a.Thm_QuantumOnePCA369_PauliPCA_pauli_hermitian_involution
open Matrix
namespace QuantumOnePCA369.PauliPCA.PMaux
open QuantumOnePCA369.PauliPCA
theorem pauli_measurement {n : ℕ} (x z : Bits n) (ρ : Matrix (Bits n) (Bits n) ℂ) :
    (∀ y : ZMod 2, ((1 / 2 : ℂ) • (1 + sgn y • pauli x z)) * ((1 / 2 : ℂ) • (1 + sgn y • pauli x z)) =
        (1 / 2 : ℂ) • (1 + sgn y • pauli x z) ∧
      ((1 / 2 : ℂ) • (1 + sgn y • pauli x z))ᴴ = (1 / 2 : ℂ) • (1 + sgn y • pauli x z)) ∧
    (∑ y : ZMod 2, (1 / 2 : ℂ) • (1 + sgn y • pauli x z)) = 1 ∧
    (∑ y : ZMod 2, sgn y * (((1 / 2 : ℂ) • (1 + sgn y • pauli x z)) * ρ).trace) =
      (pauli x z * ρ).trace := by
  obtain ⟨hH, hI⟩ := pauli_hermitian_involution x z
  have hsum : ∀ f : ZMod 2 → ℂ, ∑ w : ZMod 2, f w = f 0 + f 1 := fun f => Fin.sum_univ_two f
  have hsumM : ∀ f : ZMod 2 → Matrix (Bits n) (Bits n) ℂ, ∑ w : ZMod 2, f w = f 0 + f 1 :=
    fun f => Fin.sum_univ_two f
  have s0 : sgn 0 = 1 := by simp [sgn]
  have s1 : sgn 1 = -1 := by simp [sgn, show (1 : ZMod 2).val = 1 from rfl]
  have hss : ∀ y : ZMod 2, sgn y * sgn y = 1 := by
    intro y
    have h2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases h2 y with rfl | rfl
    · rw [s0]; ring
    · rw [s1]; ring
  have hsr : ∀ y : ZMod 2, star (sgn y) = sgn y := by intro y; simp [sgn]
  refine ⟨fun y => ⟨?_, ?_⟩, ?_, ?_⟩
  · set σ := pauli x z
    have : (1 + sgn y • σ) * (1 + sgn y • σ) = (2 : ℂ) • (1 + sgn y • σ) := by
      rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, smul_mul_smul_comm, hI, hss, one_smul,
        two_smul]
      abel
    rw [smul_mul_smul_comm, this, smul_smul]
    norm_num
  · rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul, hH, hsr]
    norm_num
  · rw [hsumM, s0, s1, ← smul_add]
    rw [show (1 : Matrix (Bits n) (Bits n) ℂ) + (1 : ℂ) • pauli x z + (1 + (-1 : ℂ) • pauli x z) =
      (2 : ℂ) • 1 by rw [two_smul]; simp; abel]
    rw [smul_smul]; norm_num
  · rw [hsum, s0, s1]
    simp only [smul_mul, add_mul, one_mul, trace_smul, trace_add, smul_eq_mul]
    ring
end QuantumOnePCA369.PauliPCA.PMaux
open Matrix QuantumOnePCA369.PauliPCA in
theorem solution :
    ∀ {n : ℕ} (x z : Bits n) (ρ : Matrix (Bits n) (Bits n) ℂ), (∀ y : ZMod 2, ((1 / 2 : ℂ) • (1 + sgn y • pauli x z)) * ((1 / 2 : ℂ) • (1 + sgn y • pauli x z)) = (1 / 2 : ℂ) • (1 + sgn y • pauli x z) ∧ ((1 / 2 : ℂ) • (1 + sgn y • pauli x z))ᴴ = (1 / 2 : ℂ) • (1 + sgn y • pauli x z)) ∧ (∑ y : ZMod 2, (1 / 2 : ℂ) • (1 + sgn y • pauli x z)) = 1 ∧ (∑ y : ZMod 2, sgn y * (((1 / 2 : ℂ) • (1 + sgn y • pauli x z)) * ρ).trace) = (pauli x z * ρ).trace := by
  intro n x z ρ
  exact QuantumOnePCA369.PauliPCA.PMaux.pauli_measurement x z ρ
