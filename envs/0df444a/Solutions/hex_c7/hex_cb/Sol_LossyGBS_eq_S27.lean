-- Prove2me | solution 1 for LossyGBS.eq_S27
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:51:48.555757+00:00
-- url     : https://prove2.me/submissions/81ed13f0-3332-40f3-a91b-25160858a642

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_ef.hex_4b.Def_LossyGBS_Setup
import Definitions.hex_ce.hex_e1.Def_LossyGBS_Sampler
import Definitions.hex_31.hex_d6.Def_LossyGBS_Reset
import Definitions.hex_28.hex_9d.Def_LossyGBS_Pair
open scoped ENNReal Matrix
open MeasureTheory Filter Topology Asymptotics
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

open LossyGBS

/-- The realification of an isometry is an isometry: `Oᵀ O = I`. -/
private lemma realify_isometry {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℂ) (hV : IsIsometry V) :
    (realify V)ᵀ * realify V = 1 := by
  have hre : ∀ i j, ∑ k, ((V k i).re * (V k j).re + (V k i).im * (V k j).im) =
      if i = j then 1 else 0 := by
    intro i j
    have h := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => (A i j).re) hV
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Matrix.one_apply] at h
    have h0 : ((if i = j then (1 : ℂ) else 0)).re = if i = j then 1 else 0 := by
      split_ifs <;> simp
    rw [h0] at h
    rw [← h]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  have him : ∀ i j, ∑ k, ((V k i).re * (V k j).im - (V k i).im * (V k j).re) = 0 := by
    intro i j
    have h := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => (A i j).im) hV
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.im_sum, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Matrix.one_apply] at h
    have h0 : ((if i = j then (1 : ℂ) else 0)).im = 0 := by split_ifs <;> simp
    rw [h0] at h
    rw [← h]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  unfold realify
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.one_apply]
    rw [← hre i j, ← Finset.sum_add_distrib]
  · ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.neg_apply, Matrix.zero_apply]
    rw [← Finset.sum_add_distrib, ← neg_eq_zero, ← Finset.sum_neg_distrib, ← him i j]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.neg_apply, Matrix.zero_apply]
    rw [← Finset.sum_add_distrib, ← him i j]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.neg_apply, Matrix.one_apply]
    rw [← hre i j, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring

theorem solution (r : ℝ) (hr : 0 < r) (N M : ℕ) (hNM : N ≤ M) (V : Matrix (Fin M) (Fin N) ℂ)
    (hV : IsIsometry V) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    phi V (shiftB η) (initialCov r η V) =
      N * η ^ 3 * (8 * n0 r ^ 3 + 6 * n0 r ^ 2 + (4 * n0 r ^ 2 + 2 * n0 r) / (1 - η)) := by
  set O := realify V with hO
  have hOO : Oᵀ * O = 1 := realify_isometry V hV
  set s := shiftB η with hs
  set S := squeezeDiag N r with hS
  have hK : initialCov r η V = O * (η • S) * Oᵀ := by
    simp only [initialCov, hO, hS, Matrix.mul_smul, Matrix.smul_mul]
  have hY : shiftY V s (initialCov r η V) = O * (η • S + s • (1 : Cov N)) * Oᵀ := by
    rw [shiftY, hK, occProj, ← hO]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hprod : shiftY V s (initialCov r η V) * initialCov r η V * initialCov r η V =
      O * ((η • S + s • (1 : Cov N)) * (η • S) * (η • S)) * Oᵀ := by
    rw [hY, hK]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Oᵀ O, hOO, Matrix.one_mul, ← Matrix.mul_assoc Oᵀ O, hOO, Matrix.one_mul]
  have htr : phi V s (initialCov r η V) =
      ((η • S + s • (1 : Cov N)) * (η • S) * (η • S)).trace := by
    unfold phi
    rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hOO, Matrix.one_mul]
  rw [htr]
  -- diagonal computation
  have hdiag : (η • S + s • (1 : Cov N)) * (η • S) * (η • S) =
      Matrix.diagonal (fun k => (η * Sum.elim (fun _ => pr r) (fun _ => -dr r) k + s) *
        (η * Sum.elim (fun _ => pr r) (fun _ => -dr r) k) *
        (η * Sum.elim (fun _ => pr r) (fun _ => -dr r) k)) := by
    rw [hS, squeezeDiag, Matrix.smul_one_eq_diagonal, ← Matrix.diagonal_smul,
      Matrix.diagonal_add, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    rfl
  rw [hdiag, Matrix.trace_diagonal, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  -- the scalar identity
  have hm : m0 r ^ 2 = n0 r ^ 2 + n0 r := by
    unfold m0 n0
    have := Real.cosh_sq r
    rw [mul_pow, this]
    ring
  have h1η : (1 - η) ≠ 0 := by linarith
  rw [hs, shiftB, pr, dr]
  linear_combination ((N : ℝ) * η ^ 3 * (6 * n0 r + 2 / (1 - η))) * hm
