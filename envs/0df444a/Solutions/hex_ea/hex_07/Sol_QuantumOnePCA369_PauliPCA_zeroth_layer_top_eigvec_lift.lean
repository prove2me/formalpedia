-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.zeroth_layer_top_eigvec_lift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:12:14.368241+00:00
-- url     : https://prove2.me/submissions/6c75b7fb-b642-4324-950a-ab1c25e49c2c

import Mathlib
open Matrix
open scoped ComplexOrder
namespace QuantumOnePCA369.PauliPCA.TEaux
theorem proj_sq {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Ut : Matrix n m ℂ) (hU : Utᴴ * Ut = 1) :
    (1 - Ut * Utᴴ)ᴴ * (1 - Ut * Utᴴ) = 1 - Ut * Utᴴ := by
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  have : Ut * Utᴴ * (Ut * Utᴴ) = Ut * Utᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Utᴴ, hU, Matrix.one_mul]
  rw [this]; abel
theorem quad_split {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Ut : Matrix n m ℂ) (hU : Utᴴ * Ut = 1) (ψ : n → ℂ) :
    star ψ ⬝ᵥ ψ = star (Utᴴ *ᵥ ψ) ⬝ᵥ (Utᴴ *ᵥ ψ) +
      star ((1 - Ut * Utᴴ) *ᵥ ψ) ⬝ᵥ ((1 - Ut * Utᴴ) *ᵥ ψ) := by
  have h1 : star (Utᴴ *ᵥ ψ) ⬝ᵥ (Utᴴ *ᵥ ψ) = star ψ ⬝ᵥ ((Ut * Utᴴ) *ᵥ ψ) := by
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, Matrix.mulVec_mulVec]
  have h2 : star ((1 - Ut * Utᴴ) *ᵥ ψ) ⬝ᵥ ((1 - Ut * Utᴴ) *ᵥ ψ) =
      star ψ ⬝ᵥ ((1 - Ut * Utᴴ) *ᵥ ψ) := by
    rw [star_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec, proj_sq Ut hU]
  rw [h1, h2, ← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
theorem re_self_nonneg {n : Type*} [Fintype n] (x : n → ℂ) : 0 ≤ (star x ⬝ᵥ x).re := by
  have := dotProduct_star_self_nonneg x
  exact (Complex.nonneg_iff.1 this).1
theorem top_eigvec_lift {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Ut : Matrix n m ℂ) (hU : Utᴴ * Ut = 1) (R : Matrix m m ℂ) (v : m → ℂ) (μ c : ℝ)
    (hv : R *ᵥ v = (μ : ℂ) • v)
    (htop : ∀ u : m → ℂ, (star u ⬝ᵥ (R *ᵥ u)).re ≤ μ * (star u ⬝ᵥ u).re)
    (hc : -c ≤ μ) :
    (Ut * R * Utᴴ - (c : ℂ) • (1 - Ut * Utᴴ)) *ᵥ (Ut *ᵥ v) = (μ : ℂ) • (Ut *ᵥ v) ∧
    ∀ w : n → ℂ, (star w ⬝ᵥ ((Ut * R * Utᴴ - (c : ℂ) • (1 - Ut * Utᴴ)) *ᵥ w)).re ≤
      μ * (star w ⬝ᵥ w).re := by
  constructor
  · have h0 : (1 - Ut * Utᴴ) *ᵥ (Ut *ᵥ v) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hU,
        Matrix.mul_one, sub_self, Matrix.zero_mulVec]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, h0, smul_zero, sub_zero,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hU, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  · intro w
    set x := Utᴴ *ᵥ w
    set y := (1 - Ut * Utᴴ) *ᵥ w
    have hq1 : star w ⬝ᵥ ((Ut * R * Utᴴ) *ᵥ w) = star x ⬝ᵥ (R *ᵥ x) := by
      rw [show x = Utᴴ *ᵥ w from rfl, star_mulVec, conjTranspose_conjTranspose,
        ← dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hq2 : star w ⬝ᵥ ((1 - Ut * Utᴴ) *ᵥ w) = star y ⬝ᵥ y := by
      rw [show y = (1 - Ut * Utᴴ) *ᵥ w from rfl, star_mulVec, ← dotProduct_mulVec,
        Matrix.mulVec_mulVec, proj_sq Ut hU]
    have hsplit := quad_split Ut hU w
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, hq1, hq2,
      hsplit, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, Complex.add_re]
    have hx := htop x
    have hy := re_self_nonneg y
    nlinarith
end QuantumOnePCA369.PauliPCA.TEaux
open Matrix in
theorem solution :
    ∀ {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (Ut : Matrix n m ℂ), Utᴴ * Ut = 1 → ∀ (R : Matrix m m ℂ) (v : m → ℂ) (μ c : ℝ), R *ᵥ v = (μ : ℂ) • v → (∀ u : m → ℂ, (star u ⬝ᵥ (R *ᵥ u)).re ≤ μ * (star u ⬝ᵥ u).re) → -c ≤ μ → (Ut * R * Utᴴ - (c : ℂ) • (1 - Ut * Utᴴ)) *ᵥ (Ut *ᵥ v) = (μ : ℂ) • (Ut *ᵥ v) ∧ ∀ w : n → ℂ, (star w ⬝ᵥ ((Ut * R * Utᴴ - (c : ℂ) • (1 - Ut * Utᴴ)) *ᵥ w)).re ≤ μ * (star w ⬝ᵥ w).re := by
  intro n m _ _ _ _ Ut hU R v μ c hv htop hc
  exact QuantumOnePCA369.PauliPCA.TEaux.top_eigvec_lift Ut hU R v μ c hv htop hc
