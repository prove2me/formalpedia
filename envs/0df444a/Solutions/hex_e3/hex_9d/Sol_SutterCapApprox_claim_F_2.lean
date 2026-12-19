-- Prove2me | solution 1 for SutterCapApprox.claim_F_2
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T01:45:55.879158+00:00
-- url     : https://prove2.me/submissions/91f02e21-39f6-4301-9e11-e06ee304e930

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics

namespace SutterF2

open Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- `‖X‖₁ = ∑ᵢ √λᵢ(XᴴX)`: unfold `SuperaddPerm.traceNorm` through the Hermitian
functional calculus and take the trace in the eigenbasis. -/
lemma traceNorm_eq_sum_sqrt_eigs (A : Matrix (Fin n) (Fin n) ℂ) :
    SuperaddPerm.traceNorm A
      = ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i) := by
  classical
  have hH : (Aᴴ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  unfold SuperaddPerm.traceNorm SuperaddPerm.msqrt SuperaddPerm.hermFun
  rw [dif_pos hH]
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul]
  simp [Matrix.trace_diagonal]

/-- `∑ᵢ λᵢ(XᴴX) = Tr XᴴX = ∑ᵢⱼ |Xᵢⱼ|²`. -/
lemma sum_eigs_eq_sum_normSq (A : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i
      = ∑ i, ∑ j, Complex.normSq (A j i) := by
  classical
  have hH : (Aᴴ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  have h1 : (Aᴴ * A).trace = ∑ i, ((hH.eigenvalues i : ℝ) : ℂ) := hH.trace_eq_sum_eigenvalues
  have h2 : (Aᴴ * A).trace = ∑ i, ∑ j, ((Complex.normSq (A j i) : ℝ) : ℂ) := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.normSq_eq_conj_mul_self]
  have h3 : (∑ i, ((hH.eigenvalues i : ℝ) : ℂ)) = ∑ i, ∑ j, ((Complex.normSq (A j i) : ℝ) : ℂ) := by
    rw [← h1, h2]
  have h4 := congrArg Complex.re h3
  simpa using h4

/-- Cauchy–Schwarz on the singular values: `‖X‖₁ = ∑√λᵢ ≤ √(n ∑λᵢ) = √(n ‖X‖_F²)`. -/
lemma traceNorm_le_sqrt (A : Matrix (Fin n) (Fin n) ℂ) :
    SuperaddPerm.traceNorm A
      ≤ Real.sqrt ((n : ℝ) * ∑ i, ∑ j, Complex.normSq (A j i)) := by
  classical
  have hH : (Aᴴ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  have hPSD : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := fun i => hPSD.eigenvalues_nonneg i
  set S : ℝ := ∑ i, Real.sqrt (hH.eigenvalues i) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hsq : S ^ 2 ≤ (n : ℝ) * ∑ i, hH.eigenvalues i := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => Real.sqrt (hH.eigenvalues i))
    simp only [Finset.card_univ, Fintype.card_fin] at h
    refine h.trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hnn i)
  rw [traceNorm_eq_sum_sqrt_eigs, ← hS, ← sum_eigs_eq_sum_normSq]
  calc S = Real.sqrt (S ^ 2) := (Real.sqrt_sq hS0).symm
    _ ≤ _ := Real.sqrt_le_sqrt hsq

/-- The Frobenius bound: on the simplex, `‖xxᵀ − yyᵀ‖_F² ≤ 4‖x − y‖₁²`. -/
lemma frob_bound (x y : Fin n → ℝ)
    (hx : x ∈ stdSimplex ℝ (Fin n)) (hy : y ∈ stdSimplex ℝ (Fin n)) :
    ∑ i, ∑ j, (x j * x i - y j * y i) ^ 2 ≤ 4 * (∑ i, |x i - y i|) ^ 2 := by
  classical
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  set L : ℝ := ∑ i, |x i - y i| with hL
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hxle : ∀ i, x i ≤ 1 := by
    intro i
    calc x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => hx0 j) (Finset.mem_univ i)
      _ = 1 := hx1
  have hyle : ∀ i, y i ≤ 1 := by
    intro i
    calc y i ≤ ∑ j, y j := Finset.single_le_sum (fun j _ => hy0 j) (Finset.mem_univ i)
      _ = 1 := hy1
  -- the five scalar sums
  set SX : ℝ := ∑ j, (x j) ^ 2 with hSX
  set SD : ℝ := ∑ i, (x i - y i) ^ 2 with hSD
  set SY : ℝ := ∑ i, (y i) ^ 2 with hSY
  set C : ℝ := ∑ j, (2 : ℝ) * (x j * (x j - y j)) with hC
  set D : ℝ := ∑ i, (x i - y i) * y i with hD
  have hSX0 : 0 ≤ SX := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hSD0 : 0 ≤ SD := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hSY0 : 0 ≤ SY := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hSX1 : SX ≤ 1 := by
    have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin n)))
      (f := x) (fun j _ => hx0 j)
    rw [hx1, one_pow] at h
    exact h
  have hSY1 : SY ≤ 1 := by
    have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin n)))
      (f := y) (fun i _ => hy0 i)
    rw [hy1, one_pow] at h
    exact h
  have hSDL : SD ≤ L ^ 2 := by
    have e : SD = ∑ i, |x i - y i| ^ 2 := by
      rw [hSD]; exact Finset.sum_congr rfl fun i _ => (sq_abs _).symm
    rw [e, hL]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => |x i - y i|) (fun i _ => abs_nonneg _)
  have hCL : |C| ≤ 2 * L := by
    have h1 : |C| ≤ ∑ j, |(2 : ℝ) * (x j * (x j - y j))| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        |(2 : ℝ) * (x j * (x j - y j))| ≤ 2 * |x j - y j| := by
      intro j _
      rw [abs_mul, abs_mul, abs_of_nonneg (hx0 j)]
      have : x j * |x j - y j| ≤ 1 * |x j - y j| :=
        mul_le_mul_of_nonneg_right (hxle j) (abs_nonneg _)
      simp only [abs_two, one_mul] at this ⊢
      linarith
    calc |C| ≤ ∑ j, |(2 : ℝ) * (x j * (x j - y j))| := h1
      _ ≤ ∑ j, 2 * |x j - y j| := Finset.sum_le_sum h2
      _ = 2 * L := by rw [hL, Finset.mul_sum]
  have hDL : |D| ≤ L := by
    have h1 : |D| ≤ ∑ i, |(x i - y i) * y i| := Finset.abs_sum_le_sum_abs _ _
    have h2 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        |(x i - y i) * y i| ≤ |x i - y i| := by
      intro i _
      rw [abs_mul, abs_of_nonneg (hy0 i)]
      have : |x i - y i| * y i ≤ |x i - y i| * 1 :=
        mul_le_mul_of_nonneg_left (hyle i) (abs_nonneg _)
      linarith
    calc |D| ≤ ∑ i, |(x i - y i) * y i| := h1
      _ ≤ ∑ i, |x i - y i| := Finset.sum_le_sum h2
      _ = L := rfl
  -- the algebraic identity
  have hid : ∑ i, ∑ j, (x j * x i - y j * y i) ^ 2 = SX * SD + C * D + SD * SY := by
    rw [Finset.sum_comm, hSX, hSD, hSY, hC, hD]
    simp only [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hid]
  have b1 : SX * SD ≤ 1 * L ^ 2 := mul_le_mul hSX1 hSDL hSD0 zero_le_one
  have b3 : SD * SY ≤ L ^ 2 * 1 := mul_le_mul hSDL hSY1 hSY0 (sq_nonneg L)
  have b2 : C * D ≤ 2 * L * L := by
    have h1 : C * D ≤ |C * D| := le_abs_self _
    have h2 : |C * D| = |C| * |D| := abs_mul _ _
    have h3 : |C| * |D| ≤ (2 * L) * L :=
      mul_le_mul hCL hDL (abs_nonneg _) (by positivity)
    linarith [h1, h2 ▸ h3]
  nlinarith [b1, b2, b3]

theorem claim_F_2' (hn : 1 ≤ n) (x y : Fin n → ℝ)
    (hx : x ∈ stdSimplex ℝ (Fin n)) (hy : y ∈ stdSimplex ℝ (Fin n)) :
    SuperaddPerm.traceNorm
        ((Matrix.vecMulVec x x - Matrix.vecMulVec y y).map (fun t : ℝ => (t : ℂ)))
      ≤ 2 * Real.sqrt n * ∑ i, |x i - y i| := by
  classical
  set A : Matrix (Fin n) (Fin n) ℂ :=
    (Matrix.vecMulVec x x - Matrix.vecMulVec y y).map (fun t : ℝ => (t : ℂ)) with hA
  set L : ℝ := ∑ i, |x i - y i| with hL
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hentry : ∀ i j, Complex.normSq (A j i) = (x j * x i - y j * y i) ^ 2 := by
    intro i j
    have e : A j i = ((x j * x i - y j * y i : ℝ) : ℂ) := by
      simp [hA, Matrix.map_apply, Matrix.sub_apply, Matrix.vecMulVec_apply]
    rw [e, Complex.normSq_ofReal, sq]
  have hfro : ∑ i, ∑ j, Complex.normSq (A j i) ≤ 4 * L ^ 2 := by
    have e : ∑ i, ∑ j, Complex.normSq (A j i)
        = ∑ i, ∑ j, (x j * x i - y j * y i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hentry i j
    rw [e, hL]
    exact frob_bound x y hx hy
  have hstep := traceNorm_le_sqrt A
  refine hstep.trans ?_
  have hmono : (n : ℝ) * ∑ i, ∑ j, Complex.normSq (A j i) ≤ (n : ℝ) * (4 * L ^ 2) :=
    mul_le_mul_of_nonneg_left hfro (Nat.cast_nonneg n)
  refine (Real.sqrt_le_sqrt hmono).trans ?_
  have : (n : ℝ) * (4 * L ^ 2) = (2 * Real.sqrt n * L) ^ 2 := by
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    ring_nf
    nlinarith [hsq]
  rw [this, Real.sqrt_sq (by positivity)]

end SutterF2

theorem solution {n : ℕ} (hn : 1 ≤ n) (x y : Fin n → ℝ)
    (hx : x ∈ stdSimplex ℝ (Fin n)) (hy : y ∈ stdSimplex ℝ (Fin n)) :
    SuperaddPerm.traceNorm
        ((Matrix.vecMulVec x x - Matrix.vecMulVec y y).map (fun t : ℝ => (t : ℂ)))
      ≤ 2 * Real.sqrt n * ∑ i, |x i - y i| :=
  SutterF2.claim_F_2' hn x y hx hy
