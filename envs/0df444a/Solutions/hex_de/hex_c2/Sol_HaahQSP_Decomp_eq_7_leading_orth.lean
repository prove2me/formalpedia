-- Prove2me | solution 1 for HaahQSP.Decomp.eq_7_leading_orth
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:45:46.241241+00:00
-- url     : https://prove2.me/submissions/dbc1760d-aa2a-4fb2-8539-9668f198408b

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Polynomial.Roots
import Definitions.hex_63.hex_28.Def_HaahQSP_Decomp_Setting

open scoped Matrix
open Polynomial HaahQSP.Decomp

namespace HaahQSPEq7

lemma circle_infinite : {η : ℂ | ‖η‖ = 1}.Infinite := by
  have hinj : Set.InjOn (fun θ : ℝ => ((Circle.exp θ : Circle) : ℂ)) (Set.Icc 0 1) := by
    intro x hx y hy hxy
    refine Circle.exp_injOn_Icc (a := 0) (b := 1) (by linarith [Real.two_le_pi]) hx hy ?_
    exact Subtype.ext hxy
  refine Set.Infinite.mono ?_ ((Set.Icc_infinite (zero_lt_one' ℝ)).image hinj)
  rintro _ ⟨θ, -, rfl⟩
  simp

lemma key (n : ℕ) (hn : 0 < n) (A B : ℤ → Mat2) (S : Set ℂ) (hS : S.Infinite)
    (h0 : ∀ t ∈ S, t ≠ 0)
    (h : ∀ t ∈ S, (∑ j ∈ Finset.Icc (-(n : ℤ)) n, t ^ j • A j) *
      (∑ k ∈ Finset.Icc (-(n : ℤ)) n, t ^ k • B k) = 1) :
    A n * B n = 0 := by
  ext a b
  set I := Finset.Icc (-(n : ℤ)) n
  set P : ℂ[X] := ∑ j ∈ I, ∑ k ∈ I, monomial ((j + k + 2 * n).toNat) ((A j * B k) a b)
  have hev : ∀ t ∈ S, P.eval t = (monomial (2 * n) ((1 : Mat2) a b)).eval t := by
    intro t ht
    have ht0 := h0 t ht
    have := congrArg (fun M : Mat2 => t ^ (2 * n) * M a b) (h t ht)
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul] at this
    rw [Finset.sum_comm] at this
    rw [eval_monomial, mul_comm, ← this]
    simp only [P, eval_finsetSum, eval_monomial]
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
    simp only [I, Finset.mem_Icc] at hj hk
    have hnn : 0 ≤ j + k + 2 * n := by omega
    have : t ^ ((j + k + 2 * n).toNat) = t ^ (2 * n) * (t ^ j * t ^ k) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn, zpow_add₀ ht0, zpow_add₀ ht0,
        ← zpow_natCast]
      push_cast; ring
    rw [this]; ring
  have hP : P = monomial (2 * n) ((1 : Mat2) a b) :=
    eq_of_infinite_eval_eq _ _ (hS.mono fun t ht => hev t ht)
  have hc := congrArg (fun p : ℂ[X] => p.coeff (4 * n)) hP
  simp only [P, finsetSum_coeff, coeff_monomial] at hc
  rw [if_neg (by omega)] at hc
  rw [Finset.sum_eq_single (n : ℤ), Finset.sum_eq_single (n : ℤ)] at hc
  · rw [if_pos (by omega)] at hc
    simpa using hc
  · intro k hk hkn
    simp only [I, Finset.mem_Icc] at hk
    rw [if_neg (by omega)]
  · intro hk; exact absurd (by simp [I]) hk
  · intro j hj hjn
    refine Finset.sum_eq_zero fun k hk => ?_
    simp only [I, Finset.mem_Icc] at hj hk
    rw [if_neg (by omega)]
  · intro hj; exact absurd (by simp [I]) hj

lemma star_eval (n : ℕ) (C : ℤ → Mat2) (η : ℂ) (hη : ‖η‖ = 1) :
    (eval n C η)ᴴ = ∑ j ∈ Finset.Icc (-(n : ℤ)) n, η ^ j • (C (-j))ᴴ := by
  have hη0 : η ≠ 0 := by rintro rfl; simp at hη
  have hconj : star η = η⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hη]; simp
  unfold HaahQSP.Decomp.eval
  rw [Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul, star_zpow₀, hconj, inv_zpow']
  refine Finset.sum_nbij' (fun j => -j) (fun j => -j) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro j _; simp
  · intro j _; simp
  · intro j _; simp

end HaahQSPEq7

open HaahQSPEq7 in
theorem solution (n : ℕ) (hn : 0 < n) (C : ℤ → HaahQSP.Decomp.Mat2)
    (hC : HaahQSP.Decomp.PSet n C) :
    (C (-(n : ℤ)))ᴴ * C (n : ℤ) = 0 ∧
    C (n : ℤ) * (C (-(n : ℤ)))ᴴ = 0 := by
  have hS0 : ∀ t ∈ {η : ℂ | ‖η‖ = 1}, t ≠ 0 := by
    rintro t ht rfl; simp at ht
  have hU : ∀ η : ℂ, ‖η‖ = 1 → eval n C η ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    fun η hη => (Matrix.mem_specialUnitaryGroup_iff.mp (hC.2 η hη)).1
  constructor
  · have := key n hn (fun j => (C (-j))ᴴ) C _ circle_infinite hS0 (fun η hη => by
      rw [← star_eval n C η hη]
      exact Matrix.mem_unitaryGroup_iff'.mp (hU η hη))
    simpa using this
  · have := key n hn C (fun j => (C (-j))ᴴ) _ circle_infinite hS0 (fun η hη => by
      rw [← star_eval n C η hη]
      exact Matrix.mem_unitaryGroup_iff.mp (hU η hη))
    simpa using this
