-- Prove2me | solution 1 for GlobalTheory.Amp.ExtPow.Zj_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:46:14.939134+00:00
-- url     : https://prove2.me/submissions/f4db06f7-befe-45de-944c-342daf56736f

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_57.hex_ac.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_MinkowskiNumberDvdFactorial
import Definitions.hex_77.hex_ab.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_UHMulInv
import Definitions.hex_83.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagGramNumberMulLeadingMinorLeTwoPow
import Theorems.hex_8c.hex_8c.Thm_GlobalTheory_Amp_ExtPow_herm_conj
import Theorems.hex_5d.hex_c3.Thm_P2M_GlobalTheory_Amp_ExtPow_herm_adj__a493a25c8f30
import Theorems.hex_3b.hex_06.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_Hpk_conjT
import Theorems.hex_d8.hex_09.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_Hpk_mulVec
import Theorems.hex_a8.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_UH
import Theorems.hex_5e.hex_cc.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_add_l
import Theorems.hex_db.hex_90.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_add_r
import Theorems.hex_be.hex_bc.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_smul_l
import Theorems.hex_8c.hex_76.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_smul_r
import Theorems.hex_16.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_sub_l
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_sub_r
import Theorems.hex_c0.hex_15.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_zero_l
import Theorems.hex_4a.hex_36.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_zero_r


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open ReciprocityTheory.ChartRestriction.DS.Xi.StepA (herm_add_l herm_add_r herm_sub_l herm_sub_r herm_smul_l herm_smul_r herm_zero_l herm_zero_r
  herm_UH Hpk_mulVec Hpk_conjT)
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.ExtPow
namespace GlobalTheory.Amp.ExtPow
theorem _root_.solution {k r j : ℕ} (hj : j ≤ r) {γ : Mat k r} (hγ : γ ∈ GG k r) : Zj k r hj γ⁻¹ = (Zj k r hj γ)ᴴ := by
  ext a b
  rw [Matrix.conjTranspose_apply, Zj, Zj, herm_conj, herm_adj' hγ]
end GlobalTheory.Amp.ExtPow
