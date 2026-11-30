-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CosetReps.dc_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:19:50.696282+00:00
-- url     : https://prove2.me/submissions/59c7f118-bbde-4085-b454-9052c2519a0e

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel
import Theorems.hex_e0.hex_27.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_lev_iff
import Theorems.hex_7f.hex_47.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_mat_slMk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HeckeFamilyMatrices.CosetReps.mat_slMk
section
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
namespace GlobalTheory.HeckeFamilyMatrices.CosetReps
open Matrix
private lemma sl2_entry_det_eq_one (g : SL(2, ℤ)) : mat g 0 0 * mat g 1 1 - mat g 0 1 * mat g 1 0 = 1 := by
  have h := g.2
  rw [Matrix.det_fin_two] at h
  exact h
private lemma det_and_entries_mul_dg_mul_mod {N l : ℕ} (p : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1) (hB : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1)
    (a1 : ((A 0 0 : ℤ) : ZMod N) = 1) (c1 : ((A 1 0 : ℤ) : ZMod N) = 0) (l1 : ((A 1 0 : ℤ) : ZMod l) = 0)
    (a2 : ((B 0 0 : ℤ) : ZMod N) = 1) (c2 : ((B 1 0 : ℤ) : ZMod N) = 0) (l2 : ((B 1 0 : ℤ) : ZMod l) = 0) :
    (A * dg 1 p * B) 0 0 * (A * dg 1 p * B) 1 1 - (A * dg 1 p * B) 0 1 * (A * dg 1 p * B) 1 0 = p ∧
    (((A * dg 1 p * B) 0 0 : ℤ) : ZMod N) = 1 ∧ (((A * dg 1 p * B) 1 0 : ℤ) : ZMod N) = 0 ∧
    (((A * dg 1 p * B) 1 0 : ℤ) : ZMod l) = 0 := by
  have h00 : (A * dg 1 p * B) 0 0 = A 0 0 * B 0 0 + A 0 1 * p * B 1 0 := by
    simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (A * dg 1 p * B) 0 1 = A 0 0 * B 0 1 + A 0 1 * p * B 1 1 := by
    simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : (A * dg 1 p * B) 1 0 = A 1 0 * B 0 0 + A 1 1 * p * B 1 0 := by
    simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (A * dg 1 p * B) 1 1 = A 1 0 * B 0 1 + A 1 1 * p * B 1 1 := by
    simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h00, h01, h10, h11]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination ((p : ℤ) * (B 0 0 * B 1 1 - B 0 1 * B 1 0)) * hA + (p : ℤ) * hB
  · push_cast
    linear_combination ((B 0 0 : ℤ) : ZMod N) * a1 + a2 + ((A 0 1 : ℤ) : ZMod N) * (p : ZMod N) * c2
  · push_cast
    linear_combination ((B 0 0 : ℤ) : ZMod N) * c1 + ((A 1 1 : ℤ) : ZMod N) * (p : ZMod N) * c2
  · push_cast
    linear_combination ((B 0 0 : ℤ) : ZMod l) * l1 + ((A 1 1 : ℤ) : ZMod l) * (p : ZMod l) * l2
end GlobalTheory.HeckeFamilyMatrices.CosetReps
end

set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CosetReps
open Matrix
namespace GlobalTheory.HeckeFamilyMatrices.CosetReps
theorem _root_.solution {N l : ℕ} (p : ℕ) (γ₁ γ₂ : SL(2, ℤ)) (h₁ : γ₁ ∈ Lev N l) (h₂ : γ₂ ∈ Lev N l) :
    (mat γ₁ * dg 1 p * mat γ₂) 0 0 * (mat γ₁ * dg 1 p * mat γ₂) 1 1 -
      (mat γ₁ * dg 1 p * mat γ₂) 0 1 * (mat γ₁ * dg 1 p * mat γ₂) 1 0 = p ∧
    (((mat γ₁ * dg 1 p * mat γ₂) 0 0 : ℤ) : ZMod N) = 1 ∧
    (((mat γ₁ * dg 1 p * mat γ₂) 1 0 : ℤ) : ZMod N) = 0 ∧
    (((mat γ₁ * dg 1 p * mat γ₂) 1 0 : ℤ) : ZMod l) = 0 := by
  rw [lev_iff] at h₁ h₂
  exact det_and_entries_mul_dg_mul_mod p (mat γ₁) (mat γ₂) (sl2_entry_det_eq_one γ₁) (sl2_entry_det_eq_one γ₂) h₁.1 h₁.2.2.1 h₁.2.2.2 h₂.1 h₂.2.2.1 h₂.2.2.2
end GlobalTheory.HeckeFamilyMatrices.CosetReps
