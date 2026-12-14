-- Prove2me | solution 1 for DCPSim.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:35:29.675803+00:00
-- url     : https://prove2.me/submissions/8eaff3a6-eac3-4427-985a-aa5c4e6a4b20

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

open DCPSim

namespace P2M_f62afef6

/-- `Z(v)` commutes with any diagonal matrix. -/
lemma diag_comm {n : ℕ} (d : Bits n → ℂ) (v : Bits n) :
    Matrix.diagonal d * Zs v = Zs v * Matrix.diagonal d := by
  unfold Zs
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  ring

lemma dot_add {n : ℕ} (v x m : Bits n) : dot v (x + m) = dot v x + dot v m := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.add_apply, mul_add]

lemma neg_one_pow_val_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  exact (pow_eq_pow_mod _ (by norm_num)).symm

/-- `Z(v) X(m) = (-1)^{⟨v,m⟩} X(m) Z(v)`. -/
lemma Xs_Zs {n : ℕ} (m v : Bits n) :
    Xs m * Zs v = ((-1 : ℂ) ^ (dot v m).val) • (Zs v * Xs m) := by
  ext y x
  unfold Xs Zs
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul]
  by_cases h : y = x + m
  · subst h
    rw [if_pos rfl, dot_add, neg_one_pow_val_add]
    have h2 : ((-1 : ℂ) ^ (dot v m).val) * ((-1 : ℂ) ^ (dot v m).val) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    linear_combination (-(-1 : ℂ) ^ (dot v x).val) * h2
  · simp [h]

/-- The property: `u Z(v) = s Z(v) u` with `s = ±1`. -/
def Prop6 {n : ℕ} (v : Bits n) (u : Mat n) : Prop :=
  ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ u * Zs v = s • (Zs v * u)

lemma gen_prop {n : ℕ} (v : Bits n) (U : Mat n) (hU : U ∈ dcpGens n) : Prop6 v U := by
  rcases hU with h | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, j, _, h⟩
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [h, one_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  · refine ⟨(-1 : ℂ) ^ (dot v (eb i)).val, ?_, ?_⟩
    · rcases neg_one_pow_eq_or ℂ (dot v (eb i)).val with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
    · rw [h]
      exact Xs_Zs (eb i) v
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [h, one_smul]
    exact diag_comm _ v
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [h, one_smul]
    exact diag_comm _ v

end P2M_f62afef6

open P2M_f62afef6

/-- arXiv:2610.06811v1, Lemma 6, p. 14. A DCP operator `L` and a product of Pauli `Z` operators
`z = Z(v)` either commute or anticommute: `Lz = ±zL`. -/
theorem solution {n : ℕ} (L : Mat n) (hL : IsDCP L) (v : Bits n) :
    L * Zs v = Zs v * L ∨ L * Zs v = -(Zs v * L) := by
  obtain ⟨u, hu, rfl⟩ := hL
  have key : Prop6 v (u : Mat n) := by
    unfold DCPGroup at hu
    induction hu using Subgroup.closure_induction with
    | mem x hx => exact gen_prop v _ hx
    | one =>
      refine ⟨1, Or.inl rfl, ?_⟩
      simp
    | mul x y _ _ hx hy =>
      obtain ⟨s, hs, hxs⟩ := hx
      obtain ⟨t, ht, hyt⟩ := hy
      refine ⟨s * t, ?_, ?_⟩
      · rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num
      · rw [Units.val_mul, Matrix.mul_assoc, hyt, Matrix.mul_smul, ← Matrix.mul_assoc, hxs,
          Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_comm s t]
    | inv x _ hx =>
      obtain ⟨s, hs, hxs⟩ := hx
      refine ⟨s, hs, ?_⟩
      have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      have h1 : ((x⁻¹ : (Mat n)ˣ) : Mat n) * (x : Mat n) = 1 := Units.inv_mul x
      have h2 : (x : Mat n) * ((x⁻¹ : (Mat n)ˣ) : Mat n) = 1 := Units.mul_inv x
      have hzx : Zs v * (x : Mat n) = s • ((x : Mat n) * Zs v) := by
        rw [hxs, smul_smul, hs2, one_smul]
      calc ((x⁻¹ : (Mat n)ˣ) : Mat n) * Zs v
          = ((x⁻¹ : (Mat n)ˣ) : Mat n) * (Zs v * (x : Mat n)) * ((x⁻¹ : (Mat n)ˣ) : Mat n) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
        _ = s • (Zs v * ((x⁻¹ : (Mat n)ˣ) : Mat n)) := by
            rw [hzx, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  obtain ⟨s, hs, hus⟩ := key
  rcases hs with rfl | rfl
  · left
    rw [hus, one_smul]
  · right
    rw [hus, neg_smul, one_smul]
