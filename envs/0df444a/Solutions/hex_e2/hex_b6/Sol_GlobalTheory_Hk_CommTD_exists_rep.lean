-- Prove2me | solution 1 for GlobalTheory.Hk.CommTD.exists_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:30:52.68343+00:00
-- url     : https://prove2.me/submissions/c317163c-269f-419e-9f63-efd8b4d494ba

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_39.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulOfDetZero
import Definitions.hex_54.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamond
import Theorems.hex_7e.hex_23.Thm_GlobalTheory_Hk_CommTD_tri_exists
import Theorems.hex_1b.hex_49.Thm_GlobalTheory_Hk_CommTD_zmod_of_mul
import Theorems.hex_b5.hex_fe.Thm_GlobalTheory_Hk_CommTD_mem_lev
import Theorems.hex_37.hex_83.Thm_GlobalTheory_Hk_CommTD_mul_cong

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.CommTD
namespace GlobalTheory.Hk.CommTD
theorem _root_.solution {N l q : ℕ} (hq : q.Prime) (hqN : ¬ q ∣ N * l) {w : SL(2, ℤ)} (hw : IsDia N l q w)
    (m : Matrix (Fin 2) (Fin 2) ℤ) (hdet : m.det = q) (h10 : ((m 1 0 : ℤ) : ZMod (N * l)) = 0)
    (h00 : ((m 0 0 : ℤ) : ZMod N) = 1) :
    ∃ γ : SL(2, ℤ), γ ∈ lev N l ∧ ∃ y, m = γ.1 * rep q w y := by
  obtain ⟨γ, y, hm⟩ := tri_exists hq m hdet
  have g00 := congrFun (congrFun hm 0) 0
  have g10 := congrFun (congrFun hm 1) 0
  rcases y with _ | u
  · simp [tri, Matrix.mul_apply, Fin.sum_univ_two] at g00 g10
    have hcop : Nat.Coprime q (N * l) := (Nat.Prime.coprime_iff_not_dvd hq).2 hqN
    have hu : IsUnit ((q : ℕ) : ZMod (N * l)) := (ZMod.unitOfCoprime q hcop).isUnit
    have c10 : ((γ 1 0 : ℤ) : ZMod (N * l)) = 0 := by
      rw [g10] at h10; push_cast at h10
      exact hu.mul_left_eq_zero.1 h10
    refine ⟨γ * w⁻¹, ?_, none, ?_⟩
    · have hwi : (((w⁻¹ : SL(2, ℤ)).1 1 0 : ℤ) : ZMod (N * l)) = 0 := by
        rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
        simp [hw.1]
      obtain ⟨a1, a2⟩ := mul_cong γ.1 (w⁻¹).1 c10 hwi
      refine mem_lev _ (by rw [Matrix.SpecialLinearGroup.coe_mul]; exact a1) ?_
      rw [Matrix.SpecialLinearGroup.coe_mul, a2]
      rw [g00] at h00
      have h1 := hw.2
      have h0 := (zmod_of_mul hw.1).1
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one]
      push_cast at h00 h1 ⊢
      rw [h1]
      linear_combination h00
    · rw [hm, rep, Matrix.SpecialLinearGroup.coe_mul, mul_assoc, ← mul_assoc (w⁻¹).1,
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, one_mul]
  · simp [tri, Matrix.mul_apply, Fin.sum_univ_two] at g00 g10
    refine ⟨γ, mem_lev γ (by rw [← g10]; exact h10) (by rw [← g00]; exact h00), some u, hm⟩
end GlobalTheory.Hk.CommTD
