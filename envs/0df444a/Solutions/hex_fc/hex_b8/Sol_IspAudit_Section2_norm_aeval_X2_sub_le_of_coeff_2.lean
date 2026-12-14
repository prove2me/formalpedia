-- Prove2me | solution 2 for IspAudit.Section2.norm_aeval_X2_sub_le_of_coeff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T09:02:27.412751+00:00
-- url     : https://prove2.me/submissions/e40d7d1f-6d98-4e47-844a-1071d45f864d

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Algebra.Group.Embedding
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_0e.hex_9c.Def_IspAudit_Section2_l1
import Definitions.hex_c5.hex_15.Def_IspAudit_Section2_ell
open Polynomial Module
open scoped InnerProductSpace
open IspAudit.Section2 (l1 ell)
theorem solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : ℂ[X]} {L : ℝ} (hp : l1 p + ell p ≤ L)
    (A B : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖aeval A (X ^ 2 * p) - aeval B (X ^ 2 * p)‖ ≤ 2 * L * ‖A - B‖ := by
  have hell0 : ∀ q : ℂ[X], 0 ≤ ell q := fun q => Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have hl10 : ∀ q : ℂ[X], 0 ≤ l1 q := fun q => Finset.sum_nonneg fun j _ => norm_nonneg _
  have SUB : ∀ q : ℂ[X], ‖aeval A q - aeval B q‖ ≤ ell q * ‖A - B‖ := by
    intro p
    have H : ∀ (W : E →L[ℂ] E), ‖aeval A p ∘L W - W ∘L aeval B p‖ ≤ ell p * ‖A ∘L W - W ∘L B‖ := by
      intro W
      have hpowA : ∀ n : ℕ, ‖A ^ n‖ ≤ 1 := by
        intro n
        induction n with
        | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
        | succ n ih =>
          rw [pow_succ]
          calc ‖A ^ n * A‖ ≤ ‖A ^ n‖ * ‖A‖ := norm_mul_le _ _
            _ ≤ 1 * 1 := mul_le_mul ih hA (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      have hpowB : ∀ n : ℕ, ‖B ^ n‖ ≤ 1 := by
        intro n
        induction n with
        | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
        | succ n ih =>
          rw [pow_succ]
          calc ‖B ^ n * B‖ ≤ ‖B ^ n‖ * ‖B‖ := norm_mul_le _ _
            _ ≤ 1 * 1 := mul_le_mul ih hB (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      set D := A ∘L W - W ∘L B
      have hj : ∀ j : ℕ, ‖(A ^ j) ∘L W - W ∘L (B ^ j)‖ ≤ j * ‖D‖ := by
        intro j
        induction j with
        | zero =>
          have : (A ^ 0) ∘L W - W ∘L (B ^ 0) = 0 := by
            ext x; simp [pow_zero]
          rw [this]; simp
        | succ n ih =>
          have key : (A ^ (n+1)) ∘L W - W ∘L (B ^ (n+1)) =
              A ∘L ((A ^ n) ∘L W - W ∘L (B ^ n)) + D ∘L (B ^ n) := by
            ext x
            simp only [D, pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, map_sub]
            abel
          rw [key]
          have h1 : ‖A ∘L ((A ^ n) ∘L W - W ∘L (B ^ n))‖ ≤ n * ‖D‖ :=
            calc _ ≤ ‖A‖ * ‖(A ^ n) ∘L W - W ∘L (B ^ n)‖ := ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ 1 * (n * ‖D‖) := mul_le_mul hA ih (norm_nonneg _) zero_le_one
              _ = n * ‖D‖ := one_mul _
          have h2 : ‖D ∘L (B ^ n)‖ ≤ ‖D‖ :=
            calc _ ≤ ‖D‖ * ‖B ^ n‖ := ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ ‖D‖ * 1 := mul_le_mul_of_nonneg_left (hpowB n) (norm_nonneg _)
              _ = ‖D‖ := mul_one _
          push_cast
          linarith [norm_add_le (A ∘L ((A ^ n) ∘L W - W ∘L (B ^ n))) (D ∘L (B ^ n))]
      have key : aeval A p ∘L W - W ∘L aeval B p =
          ∑ j ∈ p.support, p.coeff j • ((A ^ j) ∘L W - W ∘L (B ^ j)) := by
        rw [aeval_def, aeval_def, eval₂_eq_sum, eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
        ext x
        simp [← Algebra.smul_def, ContinuousLinearMap.sum_apply, map_sum, Finset.sum_sub_distrib, smul_sub]
      rw [key]
      unfold IspAudit.Section2.ell
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul]
      calc ‖p.coeff j‖ * ‖(A ^ j) ∘L W - W ∘L (B ^ j)‖ ≤ ‖p.coeff j‖ * (j * ‖D‖) :=
            mul_le_mul_of_nonneg_left (hj j) (norm_nonneg _)
        _ = (j : ℝ) * ‖p.coeff j‖ * ‖D‖ := by ring
    simpa using H (ContinuousLinearMap.id ℂ E)
  have X2 : ∀ p : ℂ[X], ell (X ^ 2 * p) ≤ 2 * (l1 p + ell p) := by
    intro p
    have hell0 : 0 ≤ ell p := by
      unfold IspAudit.Section2.ell
      exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
    by_cases hp : p = 0
    · subst hp
      simp [IspAudit.Section2.ell, IspAudit.Section2.l1]
    have hcomm : X ^ 2 * p = p * X ^ 2 := by ring
    have heq : ell (X ^ 2 * p) = ell p + 2 * l1 p := by
      rw [hcomm]
      unfold IspAudit.Section2.ell IspAudit.Section2.l1
      have hsub : (p * X ^ 2).support ⊆ p.support.image (· + 2) := by
        intro d hd
        rw [Polynomial.mem_support_iff, Polynomial.coeff_mul_X_pow'] at hd
        split_ifs at hd with h
        · exact Finset.mem_image.2 ⟨d - 2, Polynomial.mem_support_iff.2 hd, by omega⟩
        · exact absurd rfl hd
      rw [Finset.sum_subset hsub (fun d _ hd => by rw [Polynomial.notMem_support_iff.1 hd]; simp)]
      rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.coeff_mul_X_pow]
      push_cast; ring
    rw [heq]
    linarith
  refine (SUB _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  linarith [X2 p]
