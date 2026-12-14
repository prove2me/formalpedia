-- Prove2me | solution 1 for FasterRandDD.remark_1
-- status  : ACCEPTED   (prove)
-- author  : @M3
-- created : 2026-12-14T04:17:19.148777+00:00
-- url     : https://prove2.me/submissions/694c9f82-5945-4b3f-8c58-ed0f9d565788

import Mathlib
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances

open Matrix

theorem solution (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let ϕ : Fin 2 → ℂ := ![(Real.sqrt (1 - ε) : ℂ), (Real.sqrt ε : ℂ)]
    let ρ₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec ϕ (star ϕ)
    let ρ₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![((1 - ε : ℝ) : ℂ), (ε : ℂ)]
    let P₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
    1 - ρ₁ 0 0 = (ε : ℂ) ∧ 1 - ρ₂ 0 0 = (ε : ℂ) ∧
      QAlgorithms.traceNorm (P₀ - ρ₁) / 2 = Real.sqrt ε ∧
      QAlgorithms.traceNorm (P₀ - ρ₂) / 2 = ε := by
  intro ϕ ρ₁ ρ₂ P₀
  have tr (M : Matrix (Fin 2) (Fin 2) ℂ) (r : ℝ)
      (h : Mᴴ * M = algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) r) :
      QAlgorithms.traceNorm M / 2 = Real.sqrt r := by
    rw [QAlgorithms.traceNorm,h,cfc_algebraMap,Algebra.algebraMap_eq_smul_one,
      Matrix.trace_smul,Matrix.trace_one]
    norm_num [Complex.real_smul]
  have h1 : (↑(Real.sqrt (1-ε)) : ℂ)^2 = 1 - (ε:ℂ) := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hε1)
  have h2 : (↑(Real.sqrt ε) : ℂ)^2 = (ε:ℂ) := by
    exact_mod_cast Real.sq_sqrt hε0
  have entry (i j : Fin 2) : ρ₁ i j = ϕ i * star (ϕ j) := rfl
  refine ⟨?_,?_,tr _ ε ?_,(tr _ (ε^2) ?_).trans (Real.sqrt_sq hε0)⟩
  · simp [entry,ϕ,←pow_two,h1]
  · simp [ρ₂]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P₀,entry,ϕ,Matrix.mul_apply,Fin.sum_univ_two,
        Matrix.diagonal_apply,Algebra.algebraMap_eq_smul_one,
        Complex.real_smul,←pow_two,h1,h2] <;> ring_nf <;> simp [h1,h2] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P₀,ρ₂,Matrix.mul_apply, Matrix.diagonal_apply,
        Algebra.algebraMap_eq_smul_one, Complex.real_smul] <;> ring
