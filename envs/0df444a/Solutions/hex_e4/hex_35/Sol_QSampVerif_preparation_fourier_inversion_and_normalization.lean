-- Prove2me | solution 1 for QSampVerif.preparation_fourier_inversion_and_normalization
-- status  : ACCEPTED   (prove)
-- author  : @ethanlee515
-- created : 2026-12-02T19:27:23.24715+00:00
-- url     : https://prove2.me/submissions/273222c7-b33c-4496-a1d2-6bea93c44baa

import Definitions.hex_b8.hex_61.Def_QSampVerif_refMass
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

set_option autoImplicit false

namespace QSampVerif

open scoped Matrix ComplexConjugate

/-- The Fourier coefficient of one Kraus branch, with the uniform normalization of
Section 13. The preparation descriptions form the group
`(Fin e → ZMod 8) × (Fin z → ZMod 2)`. -/
noncomputable def instrumentFourierCoeff {G A B : Type*} [AddCommGroup G] [Fintype G]
    (K : G → Matrix B A ℂ) (χ : AddChar G ℂ) : Matrix B A ℂ :=
  ∑ y, ((Fintype.card G : ℂ)⁻¹ * star (χ y)) • K y

private theorem sum_char_mul_star {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (x y : G) :
    (∑ χ : AddChar G ℂ, χ x * star (χ y)) = if x = y then (Fintype.card G : ℂ) else 0 := by
  simp_rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  rw [AddChar.sum_apply_eq_ite]
  by_cases h : x = y <;> simp [add_neg_eq_zero, h]

/-- Fourier inversion reconstructs each original preparation branch. -/
theorem instrumentFourier_inversion {G A B : Type*} [AddCommGroup G] [Fintype G]
    (K : G → Matrix B A ℂ) (x : G) :
    K x = ∑ χ : AddChar G ℂ, χ x • instrumentFourierCoeff K χ := by
  classical
  have hCard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  symm
  simp only [instrumentFourierCoeff, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y, ((Fintype.card G : ℂ)⁻¹ * ∑ χ : AddChar G ℂ, χ x * star (χ y)) • K y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro χ _
      congr 1
      ring
    _ = K x := by
      simp only [sum_char_mul_star, mul_ite, mul_zero, inv_mul_cancel₀ hCard,
        ite_smul, one_smul, zero_smul, Fintype.sum_ite_eq]

private theorem instrumentFourier_conjugation {G A B : Type*} [AddCommGroup G] [Fintype G]
    [Fintype A] (K : G → Matrix B A ℂ) (Ω : Matrix A A ℂ) :
    (∑ χ : AddChar G ℂ, instrumentFourierCoeff K χ * Ω * (instrumentFourierCoeff K χ)ᴴ) =
      (Fintype.card G : ℂ)⁻¹ • ∑ x, K x * Ω * (K x)ᴴ := by
  classical
  let d : ℂ := Fintype.card G
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hStar : star d⁻¹ = d⁻¹ := by simp [d]
  have hExp (χ : AddChar G ℂ) :
      instrumentFourierCoeff K χ * Ω * (instrumentFourierCoeff K χ)ᴴ =
        ∑ y, ∑ x, ((d⁻¹ * d⁻¹) * (χ y * star (χ x))) • (K x * Ω * (K y)ᴴ) := by
    simp only [instrumentFourierCoeff, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    change star (d⁻¹ * star (χ y)) * (d⁻¹ * star (χ x)) = _
    rw [star_mul, star_star, hStar]
    ring
  simp only [hExp]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := AddChar G ℂ))]
  simp_rw [← Finset.sum_smul, ← Finset.mul_sum, sum_char_mul_star]
  have hMul : (d⁻¹ * d⁻¹) * d = d⁻¹ := by field_simp
  simp only [mul_ite, mul_zero, ite_smul, zero_smul, Fintype.sum_ite_eq, Finset.smul_sum]
  simp_rw [show (Fintype.card G : ℂ) = d from rfl, hMul]

/-- The sum of the reference masses of the Fourier coefficients equals the
average reference mass of the original branch. -/
theorem instrumentFourier_parseval {G A B : Type*} [AddCommGroup G] [Fintype G]
    [Fintype A] [Fintype B] (K : G → Matrix B A ℂ) (Ω : Matrix A A ℂ) :
    (∑ χ : AddChar G ℂ, refMass Ω (instrumentFourierCoeff K χ)) =
      (Fintype.card G : ℝ)⁻¹ * ∑ x, refMass Ω (K x) := by
  have h := congrArg (fun M : Matrix B B ℂ => M.trace.re) (instrumentFourier_conjugation K Ω)
  simpa [refMass, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, Complex.mul_re] using h

end QSampVerif

open QSampVerif

theorem solution
    {G A B S : Type*} [AddCommGroup G] [Fintype G] [Fintype A] [Fintype B] [Fintype S]
    (K : S → G → Matrix B A ℂ) (Ω : Matrix A A ℂ)
    (hBound : (Fintype.card G : ℝ)⁻¹ * (∑ x, ∑ s, refMass Ω (K s x)) ≤ 1) :
    let coeff (s : S) (χ : AddChar G ℂ) :=
      ∑ x, ((Fintype.card G : ℂ)⁻¹ * star (χ x)) • K s x
    (∀ s x, K s x = ∑ χ : AddChar G ℂ, χ x • coeff s χ) ∧
      (∑ s, ∑ χ : AddChar G ℂ, refMass Ω (coeff s χ)) =
        (Fintype.card G : ℝ)⁻¹ * (∑ x, ∑ s, refMass Ω (K s x)) ∧
      (∑ s, ∑ χ : AddChar G ℂ, refMass Ω (coeff s χ)) ≤ 1 := by
  dsimp only
  constructor
  · intro s x
    exact QSampVerif.instrumentFourier_inversion (K s) x
  have h : (∑ s, ∑ χ : AddChar G ℂ, refMass Ω (QSampVerif.instrumentFourierCoeff (K s) χ)) =
      (Fintype.card G : ℝ)⁻¹ * (∑ x, ∑ s, refMass Ω (K s x)) := by
    simp_rw [QSampVerif.instrumentFourier_parseval]
    rw [← Finset.mul_sum, Finset.sum_comm]
  exact ⟨h, h.trans_le hBound⟩

#print axioms solution
