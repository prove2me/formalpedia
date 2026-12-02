-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P74.damping_amplitude_fidelity
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:00:45.106902+00:00
-- url     : https://prove2.me/submissions/a4ab99d7-a4f3-49c5-9bc2-7b009cbba7fd

import Definitions.hex_a5.hex_63.Def_QAlgorithms_Papers_Independent_Intakethird100_P74
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 2000
noncomputable section
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate

open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P74

private theorem broad_sqrt_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    cfc Real.sqrt (Matrix.diagonal (fun i => (x i : ℂ))) =
      Matrix.diagonal (fun i => (Real.sqrt (x i) : ℂ)) := by
  let M : Matrix I I ℂ := Matrix.diagonal (fun i => (x i : ℂ))
  let A : Matrix I I ℂ := Matrix.diagonal (fun i => (Real.sqrt (x i) : ℂ))
  have hM : 0 ≤ M := (Matrix.PosSemidef.diagonal (fun i => by
    change (0 : ℂ) ≤ (x i : ℂ)
    exact Complex.zero_le_real.mpr (hx i))).nonneg
  have hA : 0 ≤ A := (Matrix.PosSemidef.diagonal (fun i => by
    change (0 : ℂ) ≤ (Real.sqrt (x i) : ℂ)
    exact Complex.zero_le_real.mpr (Real.sqrt_nonneg _))).nonneg
  have hAA : A * A = M := by
    simp only [A, M, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hx i)]
  have hbridge : CFC.sqrt M = cfc Real.sqrt M := by
    rw [CFC.sqrt_eq_real_sqrt M hM]
    exact cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)
  change cfc Real.sqrt M = A
  rw [← hbridge]
  exact CFC.sqrt_unique hAA hA

private theorem broad_rootFidelity_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (x y : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    rootFidelity (Matrix.diagonal (fun i => (x i : ℂ)))
      (Matrix.diagonal (fun i => (y i : ℂ))) = ∑ i, Real.sqrt (x i * y i) := by
  unfold rootFidelity
  rw [broad_sqrt_diagonal x hx]
  have hm : Matrix.diagonal (fun i => (Real.sqrt (x i) : ℂ)) *
      Matrix.diagonal (fun i => (y i : ℂ)) *
      Matrix.diagonal (fun i => (Real.sqrt (x i) : ℂ)) =
      Matrix.diagonal (fun i => ((x i * y i : ℝ) : ℂ)) := by
    simp only [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [← Complex.ofReal_mul]
    congr 1
    calc
      Real.sqrt (x i) * y i * Real.sqrt (x i) =
        (Real.sqrt (x i) * Real.sqrt (x i)) * y i := by ring
      _ = x i * y i := by rw [Real.mul_self_sqrt (hx i)]
  rw [hm, broad_sqrt_diagonal _ (fun i => mul_nonneg (hx i) (hy i))]
  simp [Matrix.trace_diagonal, Complex.re_sum]

open QAlgorithms.Papers.Independent.Independent2.P01

theorem solution (eta : ℝ) (he0 : 0 ≤ eta) (he1 : eta ≤ 1) :
    dampingAmplitude eta false = pureDensity (ket false) ∧
    dampingAmplitude eta true = (1 - (eta : ℂ)) • pureDensity (ket false) +
      (eta : ℂ) • pureDensity (ket true) ∧
    rootFidelity (dampingAmplitude eta false) (dampingAmplitude eta true) =
      Real.sqrt (1 - eta) := by
  have hf : dampingAmplitude eta false = pureDensity (ket false) := by
    ext a b
    cases a <;> cases b <;>
      simp [dampingAmplitude, dampingMap, damping, krausApply, dampingKraus,
        pureDensity, ket, Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply,
        Matrix.diagonal, Complex.conj_ofReal]
  have ht : dampingAmplitude eta true =
      (1 - (eta : ℂ)) • pureDensity (ket false) + (eta : ℂ) • pureDensity (ket true) := by
    ext a b
    cases a <;> cases b <;>
      simp [dampingAmplitude, dampingMap, damping, krausApply, dampingKraus,
        pureDensity, ket, Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply,
        Matrix.diagonal, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt he0, Real.mul_self_sqrt (sub_nonneg.mpr he1)]
  refine ⟨hf, ht, ?_⟩
  have hfd : dampingAmplitude eta false =
      Matrix.diagonal (fun i : Bool => ((if i then 0 else 1 : ℝ) : ℂ)) := by
    rw [hf]
    ext a b
    cases a <;> cases b <;> simp [pureDensity, ket, Matrix.diagonal]
  have htd : dampingAmplitude eta true =
      Matrix.diagonal (fun i : Bool => ((if i then eta else 1 - eta : ℝ) : ℂ)) := by
    rw [ht]
    ext a b
    cases a <;> cases b <;> simp [pureDensity, ket, Matrix.diagonal]
  rw [hfd, htd, broad_rootFidelity_diagonal]
  · simp [Fintype.sum_bool]
  · intro i
    cases i <;> norm_num
  · intro i
    cases i
    · exact sub_nonneg.mpr he1
    · exact he0

