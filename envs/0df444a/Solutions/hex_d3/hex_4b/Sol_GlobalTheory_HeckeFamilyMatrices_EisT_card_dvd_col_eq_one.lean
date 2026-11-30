-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.EisT.card_dvd_col_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:24:15.21289+00:00
-- url     : https://prove2.me/submissions/13ac982d-9eeb-4c97-a05f-bae31be7abd6

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_56.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitModularFormStatement
import Definitions.hex_25.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSlashValueAtInfty
import Theorems.hex_a2.hex_65.Thm_GlobalTheory_HeckeFamilyMatrices_EisT_dvd_col_SL_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane Filter Topology
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.EisT
open Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped Pointwise
namespace GlobalTheory.HeckeFamilyMatrices.EisT
theorem _root_.solution : ∀ (q : ℕ) (σ γ : SL(2, ℤ)), q.Prime →
  (Finset.univ.filter fun i : Fin (q + 1) => (q : ℤ) ∣ (tqFam q σ i * mat γ) 0 0 ∧ (q : ℤ) ∣ (tqFam q σ i * mat γ) 1 0).card = 1 := by
  intro q σ γ hq
  haveI : Fact q.Prime := ⟨hq⟩
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2; rwa [Matrix.det_fin_two] at this
  have hlt : ∀ i : Fin (q + 1), (i : ℕ) < q → (((q : ℤ) ∣ (tqFam q σ i * mat γ) 0 0 ∧
      (q : ℤ) ∣ (tqFam q σ i * mat γ) 1 0) ↔ ((γ 0 0 : ℤ) : ZMod q) + ((i : ℕ) : ZMod q) * ((γ 1 0 : ℤ) : ZMod q) = 0) := by
    intro i hi
    have : ((γ 0 0 : ℤ) : ZMod q) + ((i : ℕ) : ZMod q) * ((γ 1 0 : ℤ) : ZMod q)
        = ((γ 0 0 + (i : ℕ) * γ 1 0 : ℤ) : ZMod q) := by push_cast; rfl
    rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [tqFam, hi, Matrix.mul_apply, Fin.sum_univ_two]
  have hge : ∀ i : Fin (q + 1), ¬ (i : ℕ) < q → (((q : ℤ) ∣ (tqFam q σ i * mat γ) 0 0 ∧
      (q : ℤ) ∣ (tqFam q σ i * mat γ) 1 0) ↔ ((γ 1 0 : ℤ) : ZMod q) = 0) := by
    intro i hi
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [tqFam, hi, if_false, Matrix.mul_assoc, dvd_col_SL_mul]
    simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
  rw [Finset.card_eq_one]
  by_cases hc : ((γ 1 0 : ℤ) : ZMod q) = 0
  · refine ⟨Fin.last q, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hi : (i : ℕ) < q
    · rw [hlt i hi, hc, mul_zero, add_zero]
      refine ⟨fun ha => ?_, fun h => by rw [h] at hi; simp at hi⟩
      have := congrArg (fun z : ℤ => (z : ZMod q)) hd
      simp [ha, hc] at this
    · rw [hge i hi]
      refine ⟨fun _ => Fin.ext ?_, fun _ => hc⟩
      have := i.2
      simp only [Fin.val_last]; omega
  · set x : ZMod q := -((γ 0 0 : ℤ) : ZMod q) / ((γ 1 0 : ℤ) : ZMod q) with hx
    have hxl : x.val < q := ZMod.val_lt x
    refine ⟨⟨x.val, by omega⟩, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hi : (i : ℕ) < q
    · rw [hlt i hi]
      constructor
      · intro h
        apply Fin.ext
        have : ((i : ℕ) : ZMod q) = x := by
          rw [hx, eq_div_iff hc]; linear_combination h
        simp only [← this, ZMod.val_cast_of_lt hi]
      · rintro rfl
        simp only [ZMod.natCast_val, ZMod.cast_id', id]
        rw [hx, div_mul_cancel₀ _ hc]; ring
    · rw [hge i hi]
      refine ⟨fun h => absurd h hc, fun h => absurd (h ▸ hxl) hi⟩
end GlobalTheory.HeckeFamilyMatrices.EisT
