-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_injective_chart_9e5bcd92a30d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:25:48.174026+00:00
-- url     : https://prove2.me/submissions/9535df4c-4579-47db-ac90-08554f3bb068

import Mathlib
import Definitions.hex_0e.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomCharpolyForms
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
import Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
import Theorems.hex_cd.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_isHomogeneous_homog_fcb27c3f2d8e
import Theorems.hex_19.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_aeval_homog_e217b6fb2c16
import Theorems.hex_14.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_dehom_homog_fc38c46abc84
import Theorems.hex_ef.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_ne_zero_of_generic_5326028a3b37
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms
theorem _root_.solution {Ω : Type} [Field Ω] [CharZero Ω] {D : ℕ} {l : Fin (D + 1) → Ω}
    (hgen : ∀ (d : ℕ) (F : MvPolynomial (Fin (D + 1)) ℚ), F.IsHomogeneous d → aeval l F = 0 → F = 0)
    (k : Fin (D + 1)) :
    Function.Injective (aeval (R := ℚ) (fun i : {i // i ≠ k} => l i / l k)) := by
  rw [injective_iff_map_eq_zero]
  intro G hG
  set G' : MvPolynomial (Fin (D + 1)) ℚ := rename Subtype.val G with hG'
  have h1 : aeval (fun i => l i / l k) G' = 0 := by rw [hG', aeval_rename]; exact hG
  have h2 : homog k G'.totalDegree G' = 0 :=
    hgen _ _ (isHomogeneous_homog k _ G')
      (by rw [aeval_homog l k (ne_zero_of_generic hgen k) G' le_rfl, h1, mul_zero])
  have h3 : PullFormsGeneric.dehom k G' = G := by
    have : (bind₁ (fun i : Fin (D + 1) => if h : i = k then (1 : MvPolynomial {i // i ≠ k} ℚ)
        else X ⟨i, h⟩)).comp (rename (R := ℚ) (Subtype.val : {i // i ≠ k} → Fin (D + 1))) = AlgHom.id ℚ _ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [i.2]
    exact congrArg (fun φ => φ G) this
  rw [← h3, ← dehom_homog k G' le_rfl, h2]
  simp [PullFormsGeneric.dehom]
end GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms
