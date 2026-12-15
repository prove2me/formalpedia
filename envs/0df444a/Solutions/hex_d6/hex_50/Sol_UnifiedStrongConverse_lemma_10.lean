-- Prove2me | solution 1 for UnifiedStrongConverse.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T12:45:51.490174+00:00
-- url     : https://prove2.me/submissions/edb865e7-0b13-4641-8677-85d991f1dfca

import Mathlib
import Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum
import Definitions.hex_ef.hex_79.Def_UnifiedStrongConverse_Basic
import Definitions.hex_93.hex_cf.Def_UnifiedStrongConverse_GenDiv
import Definitions.hex_23.hex_a8.Def_UnifiedStrongConverse_Codes


open Matrix MatrixMap RegChannelRenyi Filter UnifiedStrongConverse
open scoped ComplexOrder Kronecker Topology

theorem solution {X Y₁ Y₂ : Type} [Fintype X] [DecidableEq X] [Fintype Y₁] [DecidableEq Y₁]
    [Fintype Y₂] [DecidableEq Y₂] (hcard : Fintype.card Y₁ * Fintype.card Y₂ ≤ Fintype.card X)
    (e : Y₁ × Y₂ → X → ℂ) (he : ∀ i j, star (e i) ⬝ᵥ e j = if i = j then 1 else 0)
    (f : Y₁ × Y₂ → Y₁ × Y₂ → ℂ) (hf : ∀ i j, star (f i) ⬝ᵥ f j = if i = j then 1 else 0) :
    let ψ : (X × Y₁) × Y₂ → ℂ := fun z =>
      ((Real.sqrt (Fintype.card Y₁ * Fintype.card Y₂ : ℝ))⁻¹ : ℂ) *
        ∑ i, e i z.1.1 * f i (z.1.2, z.2)
    let P : Matrix (X × Y₁) (X × Y₁) ℂ := (Fintype.card Y₂ : ℂ) • ptrB (pureState ψ)
    P * P = P ∧ Pᴴ = P := by
  intro ψ P
  set W : Matrix (X × Y₁) Y₂ ℂ := Matrix.of fun z y => ψ (z, y) with hW
  have hptr : ptrB (pureState ψ) = W * Wᴴ := by
    ext z z'
    simp [ptrB, pureState, Matrix.vecMulVec, Matrix.mul_apply, W, Matrix.conjTranspose_apply]
  have hP : P = (Fintype.card Y₂ : ℂ) • (W * Wᴴ) := by simp only [P, hptr]
  refine ⟨?_, ?_⟩
  swap
  · rw [hP, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp
  have hFF : ∀ a b : Y₁ × Y₂, ∑ i, star (f i a) * f i b = if a = b then 1 else 0 := by
    let F : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ := Matrix.of fun a i => f i a
    have h1 : Fᴴ * F = 1 := by
      ext i j
      have := hf i j
      simp only [dotProduct, Pi.star_apply] at this
      simp only [F, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      exact this
    have h2 : F * Fᴴ = 1 := mul_eq_one_comm.mp h1
    intro a b
    have := congrFun (congrFun h2 b) a
    simp only [F, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
    simp_rw [mul_comm (star (f _ a))]
    rw [this]
    simp only [eq_comm]
  set c : ℂ := ((Real.sqrt (Fintype.card Y₁ * Fintype.card Y₂ : ℝ))⁻¹ : ℂ) with hc
  have hWW : Wᴴ * W = ((Fintype.card Y₁ : ℂ) * (star c * c)) • 1 := by
    ext y y'
    have he' : ∀ i j, ∑ x, star (e i x) * e j x = if i = j then 1 else 0 := fun i j => by
      simpa [dotProduct] using he i j
    have step : (Wᴴ * W) y y' = star c * c * ∑ y₁ : Y₁, ∑ i, ∑ j,
        star (f j (y₁, y)) * f i (y₁, y') * ∑ x, star (e j x) * e i x := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      simp only [Matrix.conjTranspose_apply, W, ψ, Matrix.of_apply, star_mul', star_sum,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hc]
      ring
    rw [step]
    simp only [he', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      hFF, Prod.mk.injEq, true_and, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [mul_comm]
  have hstar : star c * c = (((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℂ))⁻¹ := by
    rw [hc, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity)]
    push_cast; rfl
  rw [hP]
  rcases Nat.eq_zero_or_pos (Fintype.card Y₂) with h2 | h2
  · simp [h2]
  rcases Nat.eq_zero_or_pos (Fintype.card Y₁) with h1 | h1
  · have : Wᴴ * W = 0 := by rw [hWW]; simp [h1]
    rw [Matrix.conjTranspose_mul_self_eq_zero] at this
    simp [this]
  rw [smul_mul_smul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hWW, hstar,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul]
  congr 1
  have h1' : (Fintype.card Y₁ : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have h2' : (Fintype.card Y₂ : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  push_cast
  field_simp
