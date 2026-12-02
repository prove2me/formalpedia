-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P54.gentle_measurement
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:04:34.18265+00:00
-- url     : https://prove2.me/submissions/e25c92df-0d42-4dd2-885d-1d1b48f87227

import Definitions.hex_f5.hex_bb.Def_QAlgorithms_Papers_Independent_Intakenext100_P54
import Theorems.hex_c3.hex_0d.Thm_WildeQIT_Gentle_lemma_9_4_2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

set_option autoImplicit false
noncomputable section
open scoped Matrix MatrixOrder ComplexOrder
open QAlgorithms

private theorem sqrt_bridge {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.PosSemidef) : CFC.sqrt A = cfc Real.sqrt A := by
  rw [CFC.sqrt_eq_real_sqrt A hA.nonneg]
  exact cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)

private theorem traceNorm_eq_wilde {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) : QAlgorithms.traceNorm A = WildeQIT.traceNorm A := by
  unfold QAlgorithms.traceNorm WildeQIT.traceNorm
  rw [sqrt_bridge _ (Matrix.posSemidef_conjTranspose_mul_self A)]

private theorem trace_mul_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let S := CFC.sqrt B
  have hS : Sᴴ = S := by
    change star (CFC.sqrt B) = CFC.sqrt B
    exact (CFC.sqrt_nonneg B).star_eq
  have hp := (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same S).trace_nonneg).1
  rw [hS, Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self B hB.nonneg,
    Matrix.trace_mul_comm B A] at hp
  exact hp

variable (gentle : ∀ {I : Type} [Fintype I] [DecidableEq I] (ρ E : Matrix I I ℂ),
 WildeQIT.IsDensityOperator ρ → E.PosSemidef → (1-E).PosSemidef →
 ∀ ε : ℝ, 0≤ε → ε≤1 → 1-ε≤(E*ρ).trace.re →
 WildeQIT.traceNorm (ρ-CFC.sqrt E*ρ*CFC.sqrt E) ≤ 2*Real.sqrt ε)
include gentle in
private theorem density_gentle {I : Type} [Fintype I] [DecidableEq I]
    (ρ E : Matrix I I ℂ) (hρ : IsDensityMatrix ρ) (hE : IsEffect E) :
    traceNorm (ρ - cfc Real.sqrt E * ρ * cfc Real.sqrt E) ≤
      2 * Real.sqrt (ρ * (1-E)).trace.re := by
  have h0 := trace_mul_nonneg ρ (1-E) hρ.1 hE.2
  have hpos := trace_mul_nonneg E ρ hE.1 hρ.1
  have htr : (ρ*(1-E)).trace.re = 1 - (E*ρ).trace.re := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hρ.2,
      Complex.sub_re, Complex.one_re, Matrix.trace_mul_comm ρ E]
  have hb := gentle ρ E hρ hE.1 hE.2 ((ρ*(1-E)).trace.re)
    h0 (by rw [htr]; linarith) (by rw [htr]; linarith)
  rw [traceNorm_eq_wilde, ← sqrt_bridge E hE.1]
  exact hb


private theorem twice_sqrt_le_sqrt_eight {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    2 * Real.sqrt x ≤ Real.sqrt (8*y) := by
  have hy := hx.trans hxy
  have h8 : 0 ≤ 8*y := mul_nonneg (by norm_num) hy
  have hx2 := Real.sq_sqrt hx
  have hy2 := Real.sq_sqrt h8
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [mul_pow, hx2, hy2]
  nlinarith

theorem solution {D : ℕ} (hD : 0 < D)
    (rho X : Matrix (Fin D) (Fin D) ℂ) (hrho : IsDensityMatrix rho)
    (hX : X.PosSemidef) (hXI : (1 - X).PosSemidef)
    (eps : ℝ) (heps : 0 ≤ eps) (hsuccess : 1 - eps ≤ (rho * X).trace.re) :
    traceNorm (rho - cfc Real.sqrt X * rho * cfc Real.sqrt X) ≤ Real.sqrt (8 * eps) := by
  have hloss : (rho*(1-X)).trace.re ≤ eps := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hrho.2, Complex.sub_re, Complex.one_re]
    linarith
  exact (density_gentle WildeQIT.Gentle.lemma_9_4_2 rho X hrho ⟨hX,hXI⟩).trans
    (twice_sqrt_le_sqrt_eight (trace_mul_nonneg rho (1-X) hrho.1 hXI) hloss)
