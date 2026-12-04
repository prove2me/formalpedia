-- Prove2me | solution 1 for GlobalTheory.AdelTranslate.glue_mem_hat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:44:32.884413+00:00
-- url     : https://prove2.me/submissions/b7315a8e-c9f6-43b9-99af-05dd91facf18

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_f9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUnitaryOfSelfDual
import Definitions.hex_a7.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdelicUnitaryTranslateStandardLattice
import Theorems.hex_b0.hex_bb.Thm_GlobalTheory_AdelTranslate_tv_nsmul_left
import Theorems.hex_bb.hex_9f.Thm_GlobalTheory_AdelTranslate_tv_nsmul_right
import Theorems.hex_01.hex_82.Thm_GlobalTheory_AdelTranslate_tv_mul_mem
import Theorems.hex_18.hex_b1.Thm_GlobalTheory_AdelTranslate_glue_mulVec_tv
import Theorems.hex_8c.hex_07.Thm_GlobalTheory_AdelTranslate_exists_div_idem
import Theorems.hex_fa.hex_ed.Thm_GlobalTheory_AdelTranslate_exists_div_one_sub_idem
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.AdelTranslate
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.AdelTranslate
theorem _root_.solution {L₁ L₂ : Set (Fin n → E)} {k k' : ℕ} (hk : k'.Coprime k) {γ : Matrix (Fin n) (Fin n) E}
    (h₁ : ∀ x ∈ L₁, k' • γ *ᵥ x ∈ L₂) (h₂ : ∀ x ∈ L₁, k • x ∈ L₂) :
    ∀ z ∈ hat F L₁, glue (idem F k) γ *ᵥ z ∈ hat F L₂ := by
  obtain ⟨a, ha, ea⟩ := exists_div_idem (F := F) hk
  obtain ⟨b, hb, eb⟩ := exists_div_one_sub_idem (F := F) k
  intro z hz
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨c, hc, x, hx, rfl⟩ := hz
    change glue (idem F k) γ *ᵥ tv c x ∈ _
    rw [glue_mulVec_tv, ← eb, ← ea, smul_mul_assoc, smul_mul_assoc, tv_nsmul_left, tv_nsmul_left,
      ← tv_nsmul_right, ← tv_nsmul_right]
    exact add_mem (tv_mul_mem ha hc (h₁ x hx)) (tv_mul_mem hb hc (h₂ x hx))
  | zero => rw [Matrix.mulVec_zero]; exact zero_mem _
  | add z z' _ _ hz hz' => rw [Matrix.mulVec_add]; exact add_mem hz hz'
  | neg z _ hz => rw [Matrix.mulVec_neg]; exact neg_mem hz
end GlobalTheory.AdelTranslate
