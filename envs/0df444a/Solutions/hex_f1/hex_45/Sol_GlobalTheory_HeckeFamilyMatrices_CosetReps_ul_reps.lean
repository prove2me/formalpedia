-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CosetReps.ul_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:41:10.103394+00:00
-- url     : https://prove2.me/submissions/19cd7026-f772-4cf9-8cc5-5db5ccbead4a

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel
import Theorems.hex_e0.hex_27.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_lev_iff
import Theorems.hex_7f.hex_47.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_mat_slMk
import Theorems.hex_ef.hex_dd.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_dc_entries
import Theorems.hex_4b.hex_6e.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_exists_upper
import Theorems.hex_38.hex_da.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_upper_mem
import Theorems.hex_21.hex_7c.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_upper_rel
import Theorems.hex_da.hex_32.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_cancel_left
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
private lemma mul_dg_mul_entry_ne_zero_mod_prime (l : ℕ) [Fact l.Prime] (A B : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1) (hB : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1)
    (hA10 : ((A 1 0 : ℤ) : ZMod l) = 0) (hB10 : ((B 1 0 : ℤ) : ZMod l) = 0) :
    (((A * dg 1 l * B) 0 0 : ℤ) : ZMod l) ≠ 0 := by
  have h00 : (A * dg 1 l * B) 0 0 = A 0 0 * B 0 0 + A 0 1 * l * B 1 0 := by
    simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
  have hA0 : ((A 0 0 : ℤ) : ZMod l) ≠ 0 := fun h0 => by
    have e := congrArg (Int.cast : ℤ → ZMod l) hA
    push_cast at e
    exact one_ne_zero (by linear_combination -e + ((A 1 1 : ℤ) : ZMod l) * h0 - ((A 0 1 : ℤ) : ZMod l) * hA10 : (1 : ZMod l) = 0)
  have hB0 : ((B 0 0 : ℤ) : ZMod l) ≠ 0 := fun h0 => by
    have e := congrArg (Int.cast : ℤ → ZMod l) hB
    push_cast at e
    exact one_ne_zero (by linear_combination -e + ((B 1 1 : ℤ) : ZMod l) * h0 - ((B 0 1 : ℤ) : ZMod l) * hB10 : (1 : ZMod l) = 0)
  rw [h00]
  push_cast
  rw [ZMod.natCast_self, mul_zero, zero_mul, add_zero]
  exact mul_ne_zero hA0 hB0
end GlobalTheory.HeckeFamilyMatrices.CosetReps
end

set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CosetReps
open Matrix
namespace GlobalTheory.HeckeFamilyMatrices.CosetReps
theorem _root_.solution {N l : ℕ} (hl : l.Prime) (hlN : ¬ l ∣ N) : IsDCReps (Lev N l) (dg 1 l) (ulFam l) := by
  have := Fact.mk hl
  have hlN' : IsUnit (l : ZMod N) := (ZMod.isUnit_iff_coprime l N).2 ((Nat.Prime.coprime_iff_not_dvd hl).2 hlN)
  refine ⟨fun i => upper_mem N l l i, fun γ₁ γ₂ => ?_⟩
  obtain ⟨hdet, ha, hc, hcl⟩ := dc_entries l γ₁ γ₂ γ₁.2 γ₂.2
  have h₁ := γ₁.2
  have h₂ := γ₂.2
  rw [lev_iff] at h₁ h₂
  have hx := mul_dg_mul_entry_ne_zero_mod_prime l (mat γ₁) (mat γ₂) (sl2_entry_det_eq_one γ₁) (sl2_entry_det_eq_one γ₂) h₁.2.2.2 h₂.2.2.2
  obtain ⟨j, hj, γ, hγ, hM⟩ := exists_upper hl hlN' _ hdet ha hc hcl (fun h => hx h.1)
  refine ⟨⟨j, hj⟩, ⟨⟨γ, hγ⟩, hM⟩, fun i' ⟨γ', hγ'⟩ => ?_⟩
  have h2 := cancel_left γ' γ (hγ'.symm.trans hM)
  exact Fin.ext (upper_rel i'.2 hj _ h2)
end GlobalTheory.HeckeFamilyMatrices.CosetReps
