-- Prove2me | solution 1 for TDHamSim.QueryOptimal.eq_81
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:31:44.602002+00:00
-- url     : https://prove2.me/submissions/c0c29476-01d5-45bc-906a-0bbf18e4c234

import Definitions.hex_7a.hex_28.Def_TDHamSim_QueryOptimal_Model

section
namespace TDHamSim.QueryOptimal.Dev.Eq81

open Matrix

noncomputable def J {κ ι : Type} [DecidableEq κ] [DecidableEq ι] (z : κ) : Matrix (κ × ι) ι ℂ :=
  fun x y => if x.1 = z ∧ x.2 = y then 1 else 0

theorem J_adj_mul {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] (z : κ) :
    (J (ι := ι) z)ᴴ * J (ι := ι) z = (1 : Mat ι) := by
  refine Matrix.ext fun x y => ?_
  simp only [J, mul_apply, conjTranspose_apply]
  rw [Finset.sum_eq_single (z, x)]
  · by_cases h : x = y <;> simp [h, one_apply]
  · intro b _ hb
    by_cases h : b.1 = z ∧ b.2 = x
    · exfalso; apply hb; ext <;> simp [h.1, h.2]
    · simp [h]
  · simp

theorem J_mul_adj {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] (z : κ) :
    J (ι := ι) z * (J (ι := ι) z)ᴴ = (zeroProj z : Matrix (κ × ι) (κ × ι) ℂ) := by
  refine Matrix.ext fun x y => ?_
  simp only [J, Matrix.mul_apply, Matrix.conjTranspose_apply, zeroProj]
  by_cases h : x = y ∧ x.1 = z
  · rw [Finset.sum_eq_single x.2]
    · simp [h.1, h.2]
    · intro b _ hb
      have : ¬ (x.2 = b ∧ y.1 = z ∧ y.2 = b) := by
        rintro ⟨h1, _, h3⟩; apply hb; rw [← h1]
      by_cases h4 : x.1 = z ∧ x.2 = b <;> simp_all
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro b _
    by_cases h1 : x.1 = z ∧ x.2 = b
    · by_cases h2 : y.1 = z ∧ y.2 = b
      · exfalso; apply h; refine ⟨?_, h1.1⟩; ext <;> simp_all
      · simp [h2]
    · simp [h1]

theorem block_eq {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] (z : κ)
    (M : Mat (κ × ι)) : block z M = (J (ι := ι) z)ᴴ * M * J (ι := ι) z := by
  refine Matrix.ext fun x y => ?_
  simp only [block, J, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single (z, y)]
  · rw [Finset.sum_eq_single (z, x)]
    · simp
    · intro b _ hb
      by_cases h : b.1 = z ∧ b.2 = x
      · exfalso; apply hb; ext <;> simp [h.1, h.2]
      · simp [h]
    · simp
  · intro b _ hb
    by_cases h : b.1 = z ∧ b.2 = y
    · exfalso; apply hb; ext <;> simp [h.1, h.2]
    · simp [h]
  · simp

theorem core {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (z : κ) (V : Mat (κ × ι)) (hV : IsUnitary V) :
    block z (amplify z V) = (3 : ℂ) • block z V -
      (4 : ℂ) • (block z V * (block z V).conjTranspose * block z V) := by
  obtain ⟨h1, h2⟩ := hV
  have hJ := J_adj_mul (ι := ι) z
  have hJJ := J_mul_adj (ι := ι) z
  have hb := block_eq (ι := ι) z
  rw [hb, hb]
  unfold amplify
  rw [← hJJ]
  generalize J (ι := ι) z = a at hJ ⊢
  set P : Mat (κ × ι) := a * aᴴ with hP
  have hPa : P * a = a := by
    rw [hP, Matrix.mul_assoc, hJ, Matrix.mul_one]
  have haP : aᴴ * P = aᴴ := by
    rw [hP, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have hX : V * ((2 : ℂ) • P - 1) * Vᴴ * ((2 : ℂ) • P - 1) * V =
      (4 : ℂ) • (V * P * Vᴴ * P * V) - (2 : ℂ) • (V * P) - (2 : ℂ) • (P * V) + V := by
    have e1 : V * ((2 : ℂ) • P - 1) * Vᴴ = (2 : ℂ) • (V * P * Vᴴ) - 1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h2, Matrix.mul_smul, Matrix.smul_mul]
    have e2 : ((2 : ℂ) • P - 1) * V = (2 : ℂ) • (P * V) - V := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
    have e3 : V * ((2 : ℂ) • P - 1) * Vᴴ * ((2 : ℂ) • P - 1) * V =
        (V * ((2 : ℂ) • P - 1) * Vᴴ) * (((2 : ℂ) • P - 1) * V) := by
      simp only [Matrix.mul_assoc]
    have e4 : V * P * Vᴴ * V = V * P := by
      rw [Matrix.mul_assoc (V * P), h1, Matrix.mul_one]
    rw [e3, e1, e2]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul, e4]
    simp only [Matrix.mul_assoc]
    module
  have hY : aᴴ * (V * P * Vᴴ * P * V) * a = (aᴴ * V * a) * (aᴴ * Vᴴ * a) * (aᴴ * V * a) := by
    rw [hP]; simp only [Matrix.mul_assoc]
  have hZ1 : aᴴ * (V * P) * a = aᴴ * V * a := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hPa, ← Matrix.mul_assoc]
  have hZ2 : aᴴ * (P * V) * a = aᴴ * V * a := by
    rw [← Matrix.mul_assoc aᴴ, haP]
  have hct : (aᴴ * V * a)ᴴ = aᴴ * Vᴴ * a := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hct]
  have hfin : aᴴ * (-(V * ((2 : ℂ) • P - 1) * Vᴴ * ((2 : ℂ) • P - 1) * V)) * a =
      -(aᴴ * (V * ((2 : ℂ) • P - 1) * Vᴴ * ((2 : ℂ) • P - 1) * V) * a) := by
    rw [Matrix.mul_neg, Matrix.neg_mul]
  rw [hfin, hX]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, hY, hZ1, hZ2]
  module

end TDHamSim.QueryOptimal.Dev.Eq81

namespace TDHamSim.QueryOptimal

theorem chk_eq_81 {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (z : κ) (V : Mat (κ × ι)) (hV : IsUnitary V) (U : Mat ι)
    (hblock : block z V = (1/2 : ℂ) • U) :
    block z (amplify z V) = (3 : ℂ) • block z V -
      (4 : ℂ) • (block z V * (block z V).conjTranspose * block z V) ∧
    block z (amplify z V) = (3/2 : ℂ) • U - (1/2 : ℂ) • (U * U.conjTranspose * U) := by
  have h := Dev.Eq81.core z V hV
  refine ⟨h, ?_⟩
  rw [h, hblock]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have : star (1/2 : ℂ) = 1/2 := by simp
  rw [this]
  module

end TDHamSim.QueryOptimal
end

theorem solution : type_of% @TDHamSim.QueryOptimal.chk_eq_81 := @TDHamSim.QueryOptimal.chk_eq_81
