-- Prove2me | solution 1 for IspAudit.Section2.norm_aeval_X2_sub_le_of_coeff
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T09:02:07.792494+00:00
-- url     : https://prove2.me/submissions/b8c4b15b-951b-45be-8c32-23f80656f5a6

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

-- Provenance: the audited artifact anthropics/formal-math, file Minimal/Blocks.lean,
-- at commit 6bb031d7ecd6f25331359cd20e5d4333f389da9b (Apache-2.0).  The statement and
-- the proof body are the artifact's, transcribed verbatim; the changes are the
-- namespace, the prove2.me layout, and the re-proof of the helpers.
-- --
-- This file is the proof side of the card IspAudit.Section2.norm_aeval_X2_sub_le_of_coeff: it imports no target, carries no
-- sorry, and every helper it uses is re-proved here.

namespace IspAudit.Section2.Sol_norm_aeval_X2_sub_le_of_coeff

noncomputable def wt (w : ℕ → ℝ) (p : ℂ[X]) : ℝ := ∑ j ∈ p.support, w j * ‖p.coeff j‖

theorem wt_eq_of_subset (w : ℕ → ℝ) (p : ℂ[X]) {s : Finset ℕ} (hs : p.support ⊆ s) :
    wt w p = ∑ j ∈ s, w j * ‖p.coeff j‖ := by
  refine Finset.sum_subset hs fun j _ hj => ?_
  rw [Polynomial.notMem_support_iff.1 hj, norm_zero, mul_zero]

theorem ell_eq_wt (p : ℂ[X]) : ell p = wt (fun j => (j : ℝ)) p := rfl

theorem ell_X2_mul_le (p : ℂ[X]) : ell (X ^ 2 * p) ≤ 2 * (l1 p + ell p) := by
  -- LP-2.7.1.1 [CASE] the support of X² * p is p.support shifted by 2
  have hsupp : (X ^ 2 * p).support ⊆ p.support.map (addLeftEmbedding 2) := by
    intro j hj
    rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow_mul'] at hj
    split_ifs at hj with h
    · rw [Finset.mem_map]
      exact ⟨j - 2, Polynomial.mem_support_iff.2 hj, by simp [addLeftEmbedding]; omega⟩
    · exact absurd rfl hj
  -- LP-2.7.1.2 [LEM] rewrite along the support containment
  rw [ell_eq_wt, wt_eq_of_subset _ _ hsupp, Finset.sum_map, l1, ell, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  -- LP-2.7.1.3 [ARITH] (j+2) ≤ 2 (j+1), summed
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [addLeftEmbedding_apply, Polynomial.coeff_X_pow_mul', le_add_iff_nonneg_right, zero_le,
    ite_true, add_tsub_cancel_left]
  have := norm_nonneg (p.coeff j)
  push_cast
  nlinarith

theorem aeval_eq_sum_supp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (A : E →L[ℂ] E) (p : ℂ[X]) :
    aeval A p = ∑ j ∈ p.support, p.coeff j • A ^ j := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  exact Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).symm

theorem norm_pow_le_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (A : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) (j : ℕ) : ‖A ^ j‖ ≤ 1 := by
  induction j with
  | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ j ih =>
    rw [pow_succ]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hA).trans ih)

theorem norm_pow_intertwine {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E →L[ℂ] E) (B : F →L[ℂ] F) (W : F →L[ℂ] E)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (j : ℕ) :
    ‖(A ^ j) ∘L W - W ∘L (B ^ j)‖ ≤ j * ‖A ∘L W - W ∘L B‖ := by
  induction j with
  | zero =>
    -- LP-2.4.1.1 [ARITH] the base case
    have : (A ^ 0) ∘L W - W ∘L (B ^ 0) = 0 := by
      ext v
      simp
    rw [this]
    simp
  | succ j ih =>
    -- LP-2.4.1.2 [ARITH] the telescoping identity
    have e : (A ^ (j + 1)) ∘L W - W ∘L (B ^ (j + 1)) =
        A ∘L ((A ^ j) ∘L W - W ∘L (B ^ j)) + (A ∘L W - W ∘L B) ∘L (B ^ j) := by
      ext v
      simp [pow_succ']
    rw [e]
    refine (norm_add_le _ _).trans ?_
    -- LP-2.4.1.3 [LEM] the norm of a sum of compositions
    have h1 := ContinuousLinearMap.opNorm_comp_le A ((A ^ j) ∘L W - W ∘L (B ^ j))
    have h2 := ContinuousLinearMap.opNorm_comp_le (A ∘L W - W ∘L B) (B ^ j)
    -- LP-2.4.1.4 [ARITH] the contractions of A and of B^j
    have h3 := mul_le_of_le_one_left (norm_nonneg ((A ^ j) ∘L W - W ∘L (B ^ j))) hA
    have h4 := mul_le_of_le_one_right (norm_nonneg (A ∘L W - W ∘L B)) (norm_pow_le_one B hB j)
    push_cast
    linarith

theorem norm_aeval_intertwine {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E →L[ℂ] E) (B : F →L[ℂ] F) (W : F →L[ℂ] E)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (p : ℂ[X]) :
    ‖aeval A p ∘L W - W ∘L aeval B p‖ ≤ ell p * ‖A ∘L W - W ∘L B‖ := by
  -- LP-2.5.1.1 [LEM] the support expansion on both sides
  have e : aeval A p ∘L W - W ∘L aeval B p =
      ∑ j ∈ p.support, p.coeff j • ((A ^ j) ∘L W - W ∘L (B ^ j)) := by
    rw [aeval_eq_sum_supp, aeval_eq_sum_supp]
    ext v
    simp [smul_sub, Finset.sum_sub_distrib]
  rw [e, ell, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  -- LP-2.5.1.2 [LEM] each summand is bounded by the intertwining estimate
  have := mul_le_mul_of_nonneg_left (norm_pow_intertwine A B W hA hB j) (norm_nonneg (p.coeff j))
  linarith

theorem norm_aeval_sub_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (A B : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (p : ℂ[X]) :
    ‖aeval A p - aeval B p‖ ≤ ell p * ‖A - B‖ := by
  simpa using norm_aeval_intertwine A B (ContinuousLinearMap.id ℂ E) hA hB p

end IspAudit.Section2.Sol_norm_aeval_X2_sub_le_of_coeff

theorem solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : ℂ[X]} {L : ℝ} (hp : l1 p + ell p ≤ L)
    (A B : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖aeval A (X ^ 2 * p) - aeval B (X ^ 2 * p)‖ ≤ 2 * L * ‖A - B‖ :=   (IspAudit.Section2.Sol_norm_aeval_X2_sub_le_of_coeff.norm_aeval_sub_le A B hA hB _).trans
    (mul_le_mul_of_nonneg_right ((IspAudit.Section2.Sol_norm_aeval_X2_sub_le_of_coeff.ell_X2_mul_le p).trans (by linarith)) (norm_nonneg _))
