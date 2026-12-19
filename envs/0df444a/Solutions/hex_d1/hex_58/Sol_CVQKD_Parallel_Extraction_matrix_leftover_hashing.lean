-- Prove2me | solution 1 for CVQKD.Parallel.Extraction.matrix_leftover_hashing
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:19.219814+00:00
-- url     : https://prove2.me/submissions/ea58e358-2943-4411-8213-fb3ae1faaa31

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Theorems.hex_5f.hex_03.Thm_CVQKD_Parallel_Extraction_collision_bound
import Theorems.hex_11.hex_d7.Thm_CVQKD_Parallel_Extraction_exists_whitened_block
import Theorems.hex_9b.hex_23.Thm_CVQKD_Parallel_Extraction_weighted_mean_sq_le
import Theorems.hex_0a.hex_30.Thm_CVQKD_Parallel_Extraction_weighted_traceNorm_le
import Theorems.hex_63.hex_56.Thm_CVQKD_Parallel_Extraction_whitened_collision_le
import Theorems.hex_bc.hex_da.Thm_HermitianMat_inner_ge_zero

noncomputable section

/-! Exact finite-dimensional operator-domination leftover hashing.
The common positive bound is unnormalized and may be singular. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
variable {Z K F I : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq K] [Nonempty K] [Fintype I] [DecidableEq I]

theorem solution (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (hh : TwoUniversal p h)
    (A : Z → HermitianMat I ℂ) (S : HermitianMat I ℂ)
    (hA : ∀ z, 0 ≤ A z) (hS : 0 ≤ S) (hAS : ∀ z, A z ≤ S) :
    (∑ f, p f * ∑ k, (hashDeviation (h f) A k).mat.traceNorm) ≤
      Real.sqrt ((Fintype.card K : ℝ) * S.trace * ∑ z, (A z).trace) := by
  classical
  choose B hB hBS hBA using fun z => exists_whitened_block (A z).mat S.mat (hA z) (hAS z)
  let R := fourthRoot S.mat
  let Φ := HermitianMat.conjLinear ℝ R
  have hR : R.conjTranspose = R := (fourthRoot_nonneg S.mat).isSelfAdjoint.star_eq
  have hΦ (z : Z) : Φ (B z) = A z := by
    apply HermitianMat.ext
    change R * (B z).mat * R.conjTranspose = (A z).mat
    rw [hR]
    exact hBA z
  have hrec (f : F) (k : K) : R * (hashDeviation (h f) B k).mat * R =
      (hashDeviation (h f) A k).mat := by
    have he : Φ (hashDeviation (h f) B k) = hashDeviation (h f) A k := by
      simp only [hashDeviation, map_sum, map_smul, hΦ]
    have hm := congrArg HermitianMat.mat he
    simpa only [Φ, HermitianMat.conjLinear_apply, HermitianMat.conj_apply_mat, hR] using hm
  let D := fun f k => (hashDeviation (h f) A k).mat.traceNorm
  let X := fun f k => hashDeviation (h f) B k
  have ht : 0 ≤ S.trace := HermitianMat.trace_nonneg hS
  have hd (f : F) (k : K) : D f k ^ 2 ≤ S.trace * ‖X f k‖ ^ 2 := by
    have hw := weighted_traceNorm_le S.mat hS (X f k)
    change (R * (X f k).mat * R).traceNorm ≤ Real.sqrt S.trace * ‖X f k‖ at hw
    rw [hrec] at hw
    calc
      _ ≤ (Real.sqrt S.trace * ‖X f k‖) ^ 2 :=
        pow_le_pow_left₀ (Matrix.traceNorm_nonneg _) hw 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt ht]
  have hk (f : F) : (∑ k, D f k) ^ 2 ≤
      ((Fintype.card K : ℝ) * S.trace) * ∑ k, ‖X f k‖ ^ 2 := by
    calc
      _ ≤ (Fintype.card K : ℝ) * ∑ k, D f k ^ 2 := by
        simpa only [Finset.card_univ] using
          (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := D f))
      _ ≤ (Fintype.card K : ℝ) * ∑ k, S.trace * ‖X f k‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => hd f k)) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, mul_assoc]
  have hc := collision_bound p hp h hh B (fun z z' => HermitianMat.inner_ge_zero (hB z) (hB z'))
  have hb (z : Z) : ‖B z‖ ^ 2 ≤ (A z).trace := by
    have he := whitened_collision_le S.mat (B z) (hB z) (hBS z)
    rw [hBA z] at he
    exact he
  have hcoef : 0 ≤ (Fintype.card K : ℝ) * S.trace := mul_nonneg (Nat.cast_nonneg _) ht
  apply Real.le_sqrt_of_sq_le
  change (∑ f, p f * ∑ k, D f k) ^ 2 ≤ _
  calc
    _ ≤ ∑ f, p f * (∑ k, D f k) ^ 2 := weighted_mean_sq_le p hp _
    _ ≤ ∑ f, p f * (((Fintype.card K : ℝ) * S.trace) * ∑ k, ‖X f k‖ ^ 2) :=
      Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (hk f) (hp.1 f))
    _ = ((Fintype.card K : ℝ) * S.trace) * ∑ f, p f * ∑ k, ‖X f k‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      ring
    _ ≤ ((Fintype.card K : ℝ) * S.trace) * ∑ z, ‖B z‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hc hcoef
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun z _ => hb z)) hcoef
