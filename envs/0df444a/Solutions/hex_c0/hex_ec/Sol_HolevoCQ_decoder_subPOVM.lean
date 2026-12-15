-- Prove2me | solution 1 for HolevoCQ.decoder_subPOVM
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-15T18:21:45.296522+00:00
-- url     : https://prove2.me/submissions/010083b1-a801-4ccf-a32b-4e73e9e3cc9a

import Mathlib
import Definitions.hex_b0.hex_a9.Def_HolevoCQ_IsSubPOVM
import Definitions.hex_73.hex_c1.Def_HolevoCQ_sqrtMeas

open HolevoCQ
open scoped Matrix ComplexOrder

private lemma cfc_isHermitian_eq {D : Type} [Fintype D] [DecidableEq D]
    {ρ : Matrix D D ℂ} (hρ : ρ.IsHermitian) (f : ℝ → ℝ) :
    cfc f ρ = (hρ.eigenvectorUnitary : Matrix D D ℂ) *
      Matrix.diagonal (fun i => (f (hρ.eigenvalues i) : ℂ)) *
      (hρ.eigenvectorUnitary : Matrix D D ℂ)ᴴ := by
  rw [hρ.cfc_eq f]
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Function.comp_def]

private lemma posSemidef_sum_fin {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (B : Fin N → Matrix ι ι ℂ) (hB : ∀ k, (B k).PosSemidef) :
    (∑ k, B k).PosSemidef := by
  classical
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hB a).add ih

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (B : Fin N → Matrix ι ι ℂ) (hB : ∀ k, (B k).PosSemidef) :
    IsSubPOVM (sqrtMeas B) := by
  set G : Matrix ι ι ℂ := ∑ k', B k'
  have hG : G.PosSemidef := posSemidef_sum_fin B hB
  have hGh : G.IsHermitian := hG.isHermitian
  set f : ℝ → ℝ := fun x => (Real.sqrt x)⁻¹
  set R : Matrix ι ι ℂ := genInvSqrt G
  set U : Matrix ι ι ℂ := (hGh.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hGh.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hGh.eigenvectorUnitary
  have hRspec : R = U * Matrix.diagonal (fun i => (f (hGh.eigenvalues i) : ℂ)) * Uᴴ :=
    cfc_isHermitian_eq hGh f
  have hGspec : G = U * Matrix.diagonal (fun i => (hGh.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_real_eq_id] using
      hGh.spectral_theorem
  have hRh : Rᴴ = R := by
    rw [hRspec]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Pi.star_def, Complex.star_def, Complex.conj_ofReal,
      Matrix.mul_assoc]
  constructor
  · intro k
    change (R * B k * R).PosSemidef
    have hEq : R * B k * R = R * B k * Rᴴ := by rw [hRh]
    rw [hEq]
    exact (hB k).mul_mul_conjTranspose_same R
  · have hsum : ∑ k, sqrtMeas B k = R * G * R := by
      simp only [sqrtMeas, R, G]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsum]
    have hRGR : R * G * R =
        U * Matrix.diagonal (fun i => ((f (hGh.eigenvalues i) * hGh.eigenvalues i *
          f (hGh.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
      have hstep : R * G * R =
          (U * Matrix.diagonal (fun i => (f (hGh.eigenvalues i) : ℂ)) * Uᴴ) *
          (U * Matrix.diagonal (fun i => (hGh.eigenvalues i : ℂ)) * Uᴴ) *
          (U * Matrix.diagonal (fun i => (f (hGh.eigenvalues i) : ℂ)) * Uᴴ) :=
        congrArg₂ (· * ·) (congrArg₂ (· * ·) hRspec hGspec) hRspec
      rw [hstep]
      calc U * Matrix.diagonal (fun i => (f (hGh.eigenvalues i) : ℂ)) * Uᴴ *
              (U * Matrix.diagonal (fun i => (hGh.eigenvalues i : ℂ)) * Uᴴ) *
              (U * Matrix.diagonal (fun i => (f (hGh.eigenvalues i) : ℂ)) * Uᴴ)
          = U * (Matrix.diagonal (fun i => (f (hGh.eigenvalues i) : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i => (hGh.eigenvalues i : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i => (f (hGh.eigenvalues i) : ℂ))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => (f (hGh.eigenvalues i) : ℂ)) *
              Matrix.diagonal (fun i => (hGh.eigenvalues i : ℂ)) *
              Matrix.diagonal (fun i => (f (hGh.eigenvalues i) : ℂ))) * Uᴴ := by
            rw [hUhU, Matrix.mul_one, Matrix.mul_one]
        _ = U * Matrix.diagonal (fun i => ((f (hGh.eigenvalues i) * hGh.eigenvalues i *
              f (hGh.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
            simp [Matrix.diagonal_mul_diagonal]
    have h1 : (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ : ι => (1 : ℂ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
    have hsub : (1 : Matrix ι ι ℂ) - R * G * R =
        U * Matrix.diagonal (fun i => ((1 - f (hGh.eigenvalues i) * hGh.eigenvalues i *
          f (hGh.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
      rw [h1, hRGR, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    rw [hsub]
    have hdiag : (Matrix.diagonal (fun i => ((1 - f (hGh.eigenvalues i) * hGh.eigenvalues i *
        f (hGh.eigenvalues i) : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      have hx0 : 0 ≤ hGh.eigenvalues i := hG.eigenvalues_nonneg i
      have hreal : 0 ≤ 1 - f (hGh.eigenvalues i) * hGh.eigenvalues i * f (hGh.eigenvalues i) := by
        by_cases hz : hGh.eigenvalues i = 0
        · simp [f, hz]
        · have hval : f (hGh.eigenvalues i) * hGh.eigenvalues i * f (hGh.eigenvalues i) = 1 := by
            simp only [f]
            have : (Real.sqrt (hGh.eigenvalues i))⁻¹ * hGh.eigenvalues i *
                (Real.sqrt (hGh.eigenvalues i))⁻¹ =
                hGh.eigenvalues i / (Real.sqrt (hGh.eigenvalues i) * Real.sqrt (hGh.eigenvalues i)) := by
              ring
            rw [this, Real.mul_self_sqrt hx0, div_self hz]
          rw [hval, sub_self]
      exact_mod_cast hreal
    exact hdiag.mul_mul_conjTranspose_same U
