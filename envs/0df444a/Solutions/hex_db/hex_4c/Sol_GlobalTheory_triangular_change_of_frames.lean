-- Prove2me | solution 1 for GlobalTheory.triangular_change_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:36:38.595902+00:00
-- url     : https://prove2.me/submissions/42d9505a-b598-48ea-90f3-8e5f6ce686e3

import Mathlib
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockTriangularIntegralGramUnitDet
import Theorems.hex_f1.hex_8e.Thm_GlobalTheory_TriDiagFrames_ultra
import Theorems.hex_f5.hex_54.Thm_GlobalTheory_TriDiagFrames_eq_of_sub_lt
import Theorems.hex_a3.hex_c7.Thm_GlobalTheory_TriDiagFrames_inv_entry_mem
import Theorems.hex_a1.hex_69.Thm_GlobalTheory_TriDiagFrames_mul_entry_mem
import Theorems.hex_20.hex_f0.Thm_GlobalTheory_TriDiagFrames_diag_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {K : Type} [Field K] (w : AbsoluteValue K ℝ) (O : ValuationSubring K), (∀ x, x ∈ O ↔ w x ≤ 1) →
    ∀ {N : ℕ} (G Ba Bb : Matrix (Fin N) (Fin N) K) (d ga gb : Fin N → K), Ba.BlockTriangular id → Bb.BlockTriangular id →
    (∀ i, w (Ba i i * ga i - d i) < w (d i)) → (∀ i, w (Bb i i * gb i - d i) < w (d i)) →
    (∀ i k, w ((G * Ba) i k) ≤ 1) → (∀ i k, w ((G * Bb) i k) ≤ 1) → w (G * Ba).det = 1 → w (G * Bb).det = 1 →
    ∀ i, (∀ k, k < i → ((G * Ba)⁻¹ * (G * Bb)) i k = 0) ∧ w (((G * Ba)⁻¹ * (G * Bb)) i i - ga i / gb i) < 1 := by
  intro K _ w O hO N G Ba Bb d ga gb hTa hTb hga hgb hEa hEb hDa hDb i
  have hne : ∀ B : Matrix (Fin N) (Fin N) K, w (G * B).det = 1 → IsUnit G.det ∧ IsUnit B.det := by
    intro B hB
    have h0 : (G * B).det ≠ 0 := by
      intro h; rw [h, map_zero] at hB; exact zero_ne_one hB
    rw [Matrix.det_mul] at h0
    exact ⟨isUnit_iff_ne_zero.2 (left_ne_zero_of_mul h0), isUnit_iff_ne_zero.2 (right_ne_zero_of_mul h0)⟩
  obtain ⟨hG, hUa⟩ := hne Ba hDa
  obtain ⟨-, hUb⟩ := hne Bb hDb
  have red : ∀ B C : Matrix (Fin N) (Fin N) K, (G * B)⁻¹ * (G * C) = B⁻¹ * C := by
    intro B C
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc G⁻¹, Matrix.nonsing_inv_mul _ hG,
      Matrix.one_mul]
  have triInv : ∀ B : Matrix (Fin N) (Fin N) K, B.BlockTriangular id → IsUnit B.det →
      B⁻¹.BlockTriangular id := by
    intro B hB hU
    haveI := B.invertibleOfIsUnitDet hU
    exact Matrix.blockTriangular_inv_of_blockTriangular hB
  have hTa' := triInv Ba hTa hUa
  have hTb' := triInv Bb hTb hUb
  have memA : ∀ a b, (G * Ba) a b ∈ O := fun a b => (hO _).2 (hEa a b)
  have memB : ∀ a b, (G * Bb) a b ∈ O := fun a b => (hO _).2 (hEb a b)
  have t1 : w ((Ba⁻¹ * Bb) i i) ≤ 1 := by
    rw [← red]
    exact (hO _).1 (TriDiagFrames.mul_entry_mem O _ _ (TriDiagFrames.inv_entry_mem w O hO _ memA hDa) memB i i)
  have t2 : w ((Bb⁻¹ * Ba) i i) ≤ 1 := by
    rw [← red]
    exact (hO _).1 (TriDiagFrames.mul_entry_mem O _ _ (TriDiagFrames.inv_entry_mem w O hO _ memB hDb) memA i i)
  rw [red]
  refine ⟨fun k hk => (hTa'.mul hTb) hk, ?_⟩
  have dA : Ba⁻¹ i i * Ba i i = 1 := by
    rw [← TriDiagFrames.diag_mul _ _ hTa' hTa, Matrix.nonsing_inv_mul _ hUa, Matrix.one_apply_eq]
  have dB : Bb⁻¹ i i * Bb i i = 1 := by
    rw [← TriDiagFrames.diag_mul _ _ hTb' hTb, Matrix.nonsing_inv_mul _ hUb, Matrix.one_apply_eq]
  rw [TriDiagFrames.diag_mul _ _ hTa' hTb] at t1 ⊢
  rw [TriDiagFrames.diag_mul _ _ hTb' hTa] at t2
  have ha := hga i
  have hb := hgb i
  have hα : Ba i i ≠ 0 := right_ne_zero_of_mul_eq_one dA
  have hβ : Bb i i ≠ 0 := right_ne_zero_of_mul_eq_one dB
  rw [eq_inv_of_mul_eq_one_left dA] at t1 ⊢
  rw [eq_inv_of_mul_eq_one_left dB] at t2
  rw [map_mul, map_inv₀] at t1 t2
  have h1 : w (Bb i i) ≤ w (Ba i i) := by
    rwa [inv_mul_le_iff₀ (w.pos hα), mul_one] at t1
  have h2 : w (Ba i i) ≤ w (Bb i i) := by
    rwa [inv_mul_le_iff₀ (w.pos hβ), mul_one] at t2
  have hαβ : w (Ba i i) = w (Bb i i) := le_antisymm h2 h1
  have hd : d i ≠ 0 := by
    intro h; rw [h, map_zero] at ha; exact absurd ha (not_lt.2 (w.nonneg _))
  have hgb0 : gb i ≠ 0 := by
    intro h; rw [h, mul_zero, zero_sub, AbsoluteValue.map_neg] at hb; exact lt_irrefl _ hb
  have key : (Ba i i)⁻¹ * Bb i i - ga i / gb i
      = ((Bb i i * gb i - d i) - (Ba i i * ga i - d i)) / (Ba i i * gb i) := by
    field_simp; ring
  have hnum : w ((Bb i i * gb i - d i) - (Ba i i * ga i - d i)) < w (d i) := by
    rw [sub_eq_add_neg]
    refine (TriDiagFrames.ultra w O hO _ _).trans_lt (max_lt hb ?_)
    rw [AbsoluteValue.map_neg]; exact ha
  have hden : w (Ba i i * gb i) = w (d i) := by
    rw [map_mul, hαβ, ← map_mul]; exact TriDiagFrames.eq_of_sub_lt w O hO hb
  rw [key, map_div₀, hden]
  exact (div_lt_one (w.pos hd)).2 hnum
end GlobalTheory
