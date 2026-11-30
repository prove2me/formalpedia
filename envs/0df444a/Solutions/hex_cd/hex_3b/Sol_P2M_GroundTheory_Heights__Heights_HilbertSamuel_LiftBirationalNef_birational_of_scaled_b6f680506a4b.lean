-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_birational_of_scaled_b6f680506a4b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:34:30.83488+00:00
-- url     : https://prove2.me/submissions/3360e3a0-9ad4-4e35-94de-105995246ddf

import Mathlib
import Definitions.hex_fb.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftBirationalNef
import Definitions.hex_57.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_ModelSt
import Definitions.hex_00.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalNef
import Theorems.hex_93.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_aeval_scale_ee716a4cae6f
import Theorems.hex_8e.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_isMultiHomog_subst_d7155bc1b745
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.LiftBirationalNef
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.LiftBirationalNef
theorem _root_.solution {κ : Type} [Fintype κ] {y : (Σ k, ι k) → Ω} (hy : Birational y)
    (x : κ → Ω) (e : (Σ k, ι k) → κ) (lam : K → Ω) (hlam : ∀ k, lam k ≠ 0)
    (hx : ∀ p, x (e p) = lam p.1 * y p) :
    Birational (fun p : Σ _ : Unit, κ => x p.2) := by
  intro w
  obtain ⟨d, G, H, hG, hH, hH0, hGH⟩ := hy w
  let σ : MRing ι →ₐ[ℤ] MRing (fun _ : Unit => κ) := aeval fun p => X ⟨(), e p⟩
  have hev : ∀ F : MRing ι, aeval (fun p : Σ _ : Unit, κ => x p.2) (σ F) =
      aeval (fun p => lam p.1 * y p) F := by
    intro F
    rw [← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext p
    simp [hx p]
  have hΛ : (∏ k, lam k ^ d k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hlam k)
  refine ⟨fun _ => ∑ k, d k, σ G, σ H, isMultiHomog_subst e hG, isMultiHomog_subst e hH, ?_, ?_⟩
  · rw [hev, aeval_scale lam hH]
    exact mul_ne_zero hΛ hH0
  · rw [hev, hev, aeval_scale lam hG, aeval_scale lam hH, hGH]
    ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.LiftBirationalNef
