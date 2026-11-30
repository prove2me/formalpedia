-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Small.LineModel.hasMultiplier_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:57:53.511612+00:00
-- url     : https://prove2.me/submissions/5e643fbf-700a-4b3e-b635-1914ad8b3a87

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_a2.hex_02.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplierLine
import Theorems.hex_49.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_Small_LineModel_ptsOver_complex
import Theorems.hex_03.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_Small_LineModel_hasVal_unique
import Theorems.hex_c2.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_Small_LineModel_hasVal_form
import Theorems.hex_8e.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_Small_LineModel_one_off
import Theorems.hex_34.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_Small_LineModel_coord_le_fs
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a5.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_X_ea0bbc06efc1
import Theorems.hex_c8.hex_65.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_linearIndependent_y_af19704e976b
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Small.LineModel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel
open ProjLine
namespace GlobalTheory.CompanionTheory.Ar.Small.LineModel
theorem _root_.solution : HasMultiplier (ι := GlobalTheory (Fin 2)) y ℚ triv fsLine1 0 := by
  have hX : IsMultiHomog (X ⟨(), 1⟩ : MRing (GlobalTheory (Fin 2))) (fun _ => 1) := by
    convert isMultiHomog_X (ι := GlobalTheory (Fin 2)) ⟨(), 1⟩ using 1
    funext k
    simp
  have key : ∀ {𝕜 : Type} [Field 𝕜] {z : Ix (Fin 2) → 𝕜}, z ∈ ptsOver 𝕜 (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) →
      ∀ w, HasVal (ι := GlobalTheory (Fin 2)) y (fsLine1.a - triv.a) (y ⟨(), 1⟩) z w → w = z ⟨(), 1⟩ := by
    intro 𝕜 _ z hz w hw
    refine hasVal_unique y _ _ hz hw ?_
    have := hasVal_form y hX z
    simp only [aeval_X] at this
    have e : fsLine1.a - triv.a = fun _ => ((1 : ℕ) : ℤ) := by
      funext k; simp [triv, HermLine.ofWeight, HermLine.ofCone]
    rw [e]; exact this
  have hne : y ⟨(), 1⟩ ≠ 0 := linearIndependent_y.ne_zero _
  refine ⟨y ⟨(), 1⟩, 1, ∅, 0, 0, hne, one_off y, by simp, by simp, by simp, by simp, ⟨?_, ?_⟩,
    by simp [embMean]⟩
  · intro p _ z hz _ w hw
    rw [key hz.1 w hw]
    have := norm_le_pi_norm (fun i : Fin 2 => z ⟨(), i⟩) 1
    simpa [supMet, triv, HermLine.ofWeight, HermLine.ofCone] using this
  · intro sg z hz _ _ w hw
    rw [← ptsOver_complex] at hz
    rw [key hz w hw]
    have := coord_le_fs z ⟨(), 1⟩
    simpa [triv, HermLine.ofWeight] using this
end GlobalTheory.CompanionTheory.Ar.Small.LineModel
