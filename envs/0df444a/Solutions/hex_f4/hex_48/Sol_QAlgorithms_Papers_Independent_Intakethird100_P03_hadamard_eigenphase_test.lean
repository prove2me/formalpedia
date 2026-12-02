-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P03.hadamard_eigenphase_test
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:02:50.468824+00:00
-- url     : https://prove2.me/submissions/6a723d69-0849-4454-99f3-b60eec878c70

import Definitions.hex_59.hex_a7.Def_QAlgorithms_Papers_Independent_Intakethird100_P03
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ext
import Mathlib.Tactic.LinearCombination
set_option autoImplicit false
noncomputable section
open scoped Matrix Kronecker ComplexConjugate
open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P03

private theorem act_mul {I : Type*} [Fintype I] (A B : Matrix I I ℂ)
    (x : EuclideanSpace ℂ I) : act (A*B) x = act A (act B x) := by
  ext i
  simp [act, Matrix.mulVec_mulVec]

private theorem act_one {I : Type*} [Fintype I] [DecidableEq I]
    (x : EuclideanSpace ℂ I) : act (1 : Matrix I I ℂ) x = x := by
  ext i
  simp [act]

private theorem act_tensor {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (a : EuclideanSpace ℂ I) (b : EuclideanSpace ℂ J) :
    act (A ⊗ₖ B) (tensorVec a b) = tensorVec (act A a) (act B b) := by
  ext ⟨i,j⟩
  simp only [act, tensorVec, WithLp.ofLp_toLp, PiLp.toLp_apply, Matrix.mulVec,
    dotProduct, Matrix.kronecker_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  ring

private theorem controlled_eigen {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (x : EuclideanSpace ℂ I) (z : ℂ)
    (heigen : act U x = z • x) (a : EuclideanSpace ℂ Bool) :
    act (controlled U) (tensorVec a x) =
      tensorVec (act (Matrix.diagonal (fun b : Bool => if b then z else 1)) a) x := by
  have heig (i : I) : ∑ j, U i j * x j = z*x i := by
    have h := congrArg (fun v : EuclideanSpace ℂ I => v i) heigen
    simpa [act, Matrix.mulVec, dotProduct] using h
  ext ⟨b,i⟩
  cases b
  · simp [act, controlled, tensorVec, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Matrix.one_apply]
  · simp [act, controlled, tensorVec, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type]
    calc
      _ = a true * (∑ j, U i j * x j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by rw [heig]; ring

private theorem prob_eq {I : Type*} [Fintype I] [DecidableEq I]
    (x : EuclideanSpace ℂ I) (i : I) : prob x i = ‖x i‖^2 := by
  simp [prob, ket, EuclideanSpace.inner_single_left]

private theorem marginal_tensor {I : Type*} [Fintype I] [DecidableEq I]
    (x : EuclideanSpace ℂ I) (hx : IsState x) (a : EuclideanSpace ℂ Bool) (b : Bool) :
    marginalFst (tensorVec a x) b = ‖a b‖^2 := by
  have hn : ∑ i, ‖x i‖^2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, show ‖x‖ = 1 from hx]
    norm_num
  simp only [marginalFst, prob_eq, tensorVec, PiLp.toLp_apply, norm_mul, mul_pow]
  rw [← Finset.mul_sum, hn, mul_one]


theorem solution {I : Type*} [Fintype I] [DecidableEq I]
    (N : Submodule ℂ (EuclideanSpace ℂ I)) (U : Matrix I I ℂ)
    (hU : ∃ e : N ≃ₗᵢ[ℂ] N, ∀ x : N, act U x.val = (e x).val)
    (phi : ℝ) (x : EuclideanSpace ℂ I) (hx : x ∈ N) (hnorm : IsState x)
    (heigen : act U x = Complex.exp (2 * Real.pi * phi * Complex.I) • x) :
    (∀ a : EuclideanSpace ℂ Bool,
      act (eigenphaseTest U) (tensorVec a x) = tensorVec (act (phaseAncilla phi) a) x) ∧
    act (eigenphaseTest U) (tensorVec (ket false) x) =
      tensorVec (WithLp.toLp 2 (fun b : Bool =>
        if b then (1 - Complex.exp (2 * Real.pi * phi * Complex.I)) / 2
        else (1 + Complex.exp (2 * Real.pi * phi * Complex.I)) / 2)) x ∧
    marginalFst (act (eigenphaseTest U) (tensorVec (ket false) x)) false =
      (1 + Real.cos (2 * Real.pi * phi)) / 2 ∧
    marginalFst (act (eigenphaseTest U) (tensorVec (ket false) x)) true =
      (1 - Real.cos (2 * Real.pi * phi)) / 2 := by
  have hact (a : EuclideanSpace ℂ Bool) :
      act (eigenphaseTest U) (tensorVec a x) = tensorVec (act (phaseAncilla phi) a) x := by
    simp only [eigenphaseTest, act_mul, act_tensor, act_one]
    rw [controlled_eigen U x _ heigen]
    rw [act_tensor, act_one]
    simp only [phaseAncilla, act_mul]
  have hc : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (1/2:ℂ) := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne'
    rw [← mul_inv, ← sq, h2]
    norm_num
  have ha : act (phaseAncilla phi) (ket false) =
      WithLp.toLp 2 (fun b : Bool =>
        if b then (1 - Complex.exp (2 * Real.pi * phi * Complex.I)) / 2
        else (1 + Complex.exp (2 * Real.pi * phi * Complex.I)) / 2) := by
    ext b
    cases b
    · simp [phaseAncilla, act, ket, hadamard, Matrix.mulVec, Matrix.mul_apply,
        dotProduct, Fintype.sum_bool]
      linear_combination (1 + Complex.exp (2 * Real.pi * phi * Complex.I)) * hc
    · simp [phaseAncilla, act, ket, hadamard, Matrix.mulVec, Matrix.mul_apply,
        dotProduct, Fintype.sum_bool]
      linear_combination (1 - Complex.exp (2 * Real.pi * phi * Complex.I)) * hc
  let z : ℂ := Complex.exp (2 * Real.pi * phi * Complex.I)
  have hz : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    simp [z, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hre : z.re = Real.cos (2 * Real.pi * phi) := by
    simp [z, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  have hp : ‖(1+z)/2‖^2 = (1 + Real.cos (2 * Real.pi * phi))/2 := by
    rw [norm_div, div_pow]
    simp only [← Complex.normSq_eq_norm_sq]
    norm_num [Complex.normSq_add, hz, hre]
    ring
  have hm : ‖(1-z)/2‖^2 = (1 - Real.cos (2 * Real.pi * phi))/2 := by
    rw [norm_div, div_pow]
    simp only [← Complex.normSq_eq_norm_sq]
    norm_num [Complex.normSq_sub, hz, hre]
    ring
  refine ⟨hact, ?_, ?_, ?_⟩
  · rw [hact, ha]
  · rw [hact, marginal_tensor x hnorm, ha]
    exact hp
  · rw [hact, marginal_tensor x hnorm, ha]
    exact hm
