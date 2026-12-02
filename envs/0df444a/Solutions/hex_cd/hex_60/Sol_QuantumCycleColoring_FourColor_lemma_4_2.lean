-- Prove2me | solution 1 for QuantumCycleColoring.FourColor.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:54:33.697754+00:00
-- url     : https://prove2.me/submissions/853b7695-90b0-4181-9f38-ea615b746b37

import Mathlib
import Definitions.hex_21.hex_b2.Def_QuantumCycleColoring_FourColor_MatrixAnalysis

section
open scoped Kronecker ComplexOrder

namespace QuantumCycleColoring.FourColor.Dev.L42

open Matrix
open QuantumCycleColoring.FourColor

variable {d : Type} [Fintype d] [DecidableEq d]

theorem energyA_sum {K : ℕ} (Λ : Matrix d d ℂ) (P : Fin K → Matrix (d × d) (d × d) ℂ) :
    energyA Λ (∑ k, P k) = ∑ k, energyA Λ (P k) := by
  ext j j'
  simp [energyA, ptraceA, Matrix.mul_sum, Matrix.sum_apply]
  exact Finset.sum_comm

theorem energyB_sum {K : ℕ} (Λ : Matrix d d ℂ) (P : Fin K → Matrix (d × d) (d × d) ℂ) :
    energyB Λ (∑ k, P k) = ∑ k, energyB Λ (P k) := by
  ext j j'
  simp [energyB, ptraceB, Matrix.mul_sum, Matrix.sum_apply]
  exact Finset.sum_comm

theorem energyA_rank (Λ M : Matrix d d ℂ) :
    energyA Λ (ketBra (vecM M)) = Mᴴ * (Λ * Λ) * M := by
  ext j j'
  simp [energyA, ptraceA, ketBra, vecM, Matrix.vecMulVec_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Matrix.conjTranspose_apply, Finset.sum_mul,
    Finset.mul_sum, Matrix.kroneckerMap_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
  ring

theorem energyB_rank (Λ M : Matrix d d ℂ) :
    energyB Λ (ketBra (vecM M)) = M * (conjM Λ * conjM Λ)ᵀ * Mᴴ := by
  ext i i'
  simp [energyB, ptraceB, ketBra, vecM, Matrix.vecMulVec_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Matrix.conjTranspose_apply, Finset.sum_mul,
    Finset.mul_sum, Matrix.kroneckerMap_apply, conjM, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
  ring

theorem frob_sq_c {m k : Type} [Fintype m] [Fintype k] (X : Matrix m k ℂ) :
    ((frobNorm X ^ 2 : ℝ) : ℂ) = Matrix.trace (X * Xᴴ) := by
  unfold frobNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

theorem conjM_transpose {Λ : Matrix d d ℂ} (hΛ : Λ.PosSemidef) : (conjM Λ)ᵀ = Λ := by
  ext i j
  simpa [conjM] using hΛ.isHermitian.apply i j

theorem trace_eq {Λ : Matrix d d ℂ} (hΛ : Λ.PosSemidef) (M N : Matrix d d ℂ) :
    Matrix.trace (Λ * (Mᴴ * (Λ * Λ) * M) * Λ * (N * (conjM Λ * conjM Λ)ᵀ * Nᴴ)) =
      ((frobNorm (Λ * M * Λ * N * Λ) ^ 2 : ℝ) : ℂ) := by
  have hH : Λᴴ = Λ := hΛ.isHermitian.eq
  rw [frob_sq_c, Matrix.transpose_mul, conjM_transpose hΛ]
  simp only [Matrix.conjTranspose_mul, hH]
  simp only [Matrix.mul_assoc]
  have := Matrix.trace_mul_comm (Λ * (M * (Λ * (N * (Λ * (Λ * Nᴴ)))))) (Λ * (Mᴴ * Λ))
  simp only [Matrix.mul_assoc] at this
  exact this.symm

end QuantumCycleColoring.FourColor.Dev.L42

namespace QuantumCycleColoring.FourColor

open Matrix Dev.L42

theorem chk_lemma_4_2 {d : Type} [Fintype d] [DecidableEq d]
    (P : Matrix (d × d) (d × d) ℂ) (hP : P.PosSemidef)
    (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) :
    (∀ (K : ℕ) (M : Fin K → Matrix d d ℂ), P = ∑ k, ketBra (vecM (M k)) →
      energy Λ P = ∑ k, ∑ l, frobNorm (Λ * M k * Λ * M l * Λ) ^ 2) ∧
    (∃ (K : ℕ) (M : Fin K → Matrix d d ℂ), P = ∑ k, ketBra (vecM (M k))) := by
  constructor
  · intro K M hPM
    unfold energy
    rw [hPM, energyA_sum, energyB_sum]
    simp only [energyA_rank, energyB_rank]
    have : Matrix.trace (Λ * (∑ k, (M k)ᴴ * (Λ * Λ) * M k) * Λ *
        ∑ l, M l * (conjM Λ * conjM Λ)ᵀ * (M l)ᴴ) =
        ∑ k, ∑ l, ((frobNorm (Λ * M k * Λ * M l * Λ) ^ 2 : ℝ) : ℂ) := by
      simp only [Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [← trace_eq hΛ (M k) (M l)]
    rw [this]
    simp only [Complex.re_sum, Complex.ofReal_re]
  · obtain ⟨K, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hP
    refine ⟨K, fun k => Matrix.of fun i j => v k (i, j), ?_⟩
    rw [hv]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : vecM (Matrix.of fun i j => v k (i, j)) = v k := by
      funext p; rfl
    simp only [ketBra, this]

end QuantumCycleColoring.FourColor
end

theorem solution : type_of% @QuantumCycleColoring.FourColor.chk_lemma_4_2 := @QuantumCycleColoring.FourColor.chk_lemma_4_2
