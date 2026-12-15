-- Prove2me | solution 1 for CollectivityEntanglement.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:29:34.339855+00:00
-- url     : https://prove2.me/submissions/2ef68dee-42e4-4ab1-82ea-34213bbb9c7b

import Mathlib
import Definitions.hex_be.hex_23.Def_CollectivityEntanglement_Basic

open scoped BigOperators Matrix ComplexOrder

open CollectivityEntanglement

theorem ce15_opNorm_sub {κ : Type*} [Fintype κ] [DecidableEq κ] (X : Matrix κ κ ℂ)
    (hX : X.IsHermitian) : (((opNorm X : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - X).PosSemidef := by
  open scoped Matrix.Norms.L2Operator MatrixOrder in
  have h := IsSelfAdjoint.le_algebraMap_norm_self (A := Matrix κ κ ℂ) (a := X) hX
  rw [Matrix.le_iff] at h
  have e : ((opNorm X : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) = algebraMap ℝ (Matrix κ κ ℂ) ‖X‖ := by
    rw [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
    rfl
  rw [e]
  exact h

theorem ce15_algebra {κ : Type*} [Fintype κ] [DecidableEq κ] (X P : Matrix κ κ ℂ) (c n : ℂ)
    (hPP : P * P = P) (hPXP : P * X * P = c • P) :
    (2 * c) • (1 : Matrix κ κ ℂ) + (2 * n) • (1 - P) - X =
      (P - (1 - P)) * X * (P - (1 - P)) + (2 * c) • ((1 - P) * 1 * (1 - P)) +
        (2 : ℂ) • ((1 - P) * (n • 1 - X) * (1 - P)) := by
  have h1 : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub, mul_sub, hPP]; simp
  have h2 : (P - (1 - P)) * X * (P - (1 - P)) = (4 * c) • P - 2 • (P * X) - 2 • (X * P) + X := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hPXP]
    rw [show P * X * P = c • P from hPXP] at *
    module
  have h3 : (1 - P) * (n • 1 - X) * (1 - P) = n • (1 - P) - (X - P * X - X * P + c • P) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hPP, hPXP]
    module
  rw [h2, h3, mul_one, h1]
  module

theorem solution {κ : Type*} [Fintype κ] [DecidableEq κ] (X : Matrix κ κ ℂ) (hX : X.PosSemidef)
    (e : κ → ℂ) (he : vnorm e = 1) :
    ((2 * (expect X e).re : ℝ) • (1 : Matrix κ κ ℂ) + ((2 * opNorm X : ℝ) : ℂ) • (1 - ketbra e e) -
      X).PosSemidef := by
  set P := ketbra e e with hPdef
  have hsum : ∑ k, star (e k) * e k = 1 := by
    have h0 : ∑ k, Complex.normSq (e k) = 1 := by
      have := he; unfold vnorm at this
      rw [Real.sqrt_eq_one] at this; exact this
    have : ∑ k, star (e k) * e k = ((∑ k, Complex.normSq (e k) : ℝ) : ℂ) := by
      push_cast; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.normSq_eq_conj_mul_self]; rfl
    rw [this, h0]; simp
  have hPh : Pᴴ = P := by
    ext i j; simp [hPdef, ketbra, Matrix.conjTranspose_apply, mul_comm]
  have hPP : P * P = P := by
    ext i j
    simp only [hPdef, ketbra, Matrix.mul_apply]
    calc ∑ k, e i * star (e k) * (e k * star (e j))
        = e i * (∑ k, star (e k) * e k) * star (e j) := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_; ring
      _ = e i * star (e j) := by rw [hsum]; ring
  have hexp : expect X e = ∑ k, ∑ l, star (e k) * X k l * e l := by
    simp only [expect, CollectivityEntanglement.inner, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_; ring
  have hPXP : P * X * P = expect X e • P := by
    ext i j
    simp only [hPdef, ketbra, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hexp, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_; ring
  have hc0 : 0 ≤ expect X e := by
    have := hX.dotProduct_mulVec_nonneg e
    convert this using 1
    simp only [hexp, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_; ring
  have hcre : ((expect X e).re : ℂ) = expect X e := by
    rw [Complex.nonneg_iff] at hc0
    exact Complex.ext rfl (by simp [hc0.2])
  have hQ : (1 - P)ᴴ = 1 - P := by simp [Matrix.conjTranspose_sub, hPh]
  have hD : (P - (1 - P))ᴴ = P - (1 - P) := by simp [Matrix.conjTranspose_sub, hPh]
  have hA := hX.mul_mul_conjTranspose_same (P - (1 - P))
  have hB := (Matrix.PosSemidef.one (n := κ) (R := ℂ)).mul_mul_conjTranspose_same (1 - P)
  have hC := (ce15_opNorm_sub X hX.1).mul_mul_conjTranspose_same (1 - P)
  rw [hD] at hA; rw [hQ] at hB hC
  have h2c : (0 : ℂ) ≤ 2 * expect X e := by positivity
  have key := (hA.add (hB.smul h2c)).add (hC.smul (show (0 : ℂ) ≤ 2 by norm_num))
  rw [← ce15_algebra X P (expect X e) (opNorm X : ℂ) hPP hPXP] at key
  convert key using 2
  · rw [← Complex.coe_smul]; push_cast; rw [hcre]
