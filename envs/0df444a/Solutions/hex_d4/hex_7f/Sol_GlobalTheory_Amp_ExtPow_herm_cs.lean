-- Prove2me | solution 1 for GlobalTheory.Amp.ExtPow.herm_cs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:35:10.34485+00:00
-- url     : https://prove2.me/submissions/5a53dd19-5061-424a-b7a3-f9101c01d94e

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_57.hex_ac.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_MinkowskiNumberDvdFactorial
import Definitions.hex_77.hex_ab.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_UHMulInv
import Definitions.hex_83.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagGramNumberMulLeadingMinorLeTwoPow
import Theorems.hex_8c.hex_8c.Thm_GlobalTheory_Amp_ExtPow_herm_conj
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
theorem _root_.solution {k r : ℕ} (S : Submodule ℂ (Fin (2 * r + k + 1) → ℂ))
    (hS : ∀ v ∈ S, 0 ≤ (herm (Hpk k r) v v).re) (u v : Fin (2 * r + k + 1) → ℂ) (hu : u ∈ S) (hv : v ∈ S) :
    ‖herm (Hpk k r) u v‖ ^ 2 ≤ (herm (Hpk k r) u u).re * (herm (Hpk k r) v v).re := by
  let c : PreInnerProductSpace.Core ℂ S :=
    { inner := fun x y => herm (Hpk k r) y x
      conj_inner_symm := fun x y => herm_conj _ _
      re_inner_nonneg := fun x => hS x x.2
      add_left := fun x y z => herm_add_r _ _ _ _
      smul_left := fun x y a => herm_smul_r _ _ _ _ }
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ S _ _ _ c ⟨u, hu⟩ ⟨v, hv⟩
  change ‖herm (Hpk k r) v u‖ * ‖herm (Hpk k r) u v‖ ≤ (herm (Hpk k r) u u).re * (herm (Hpk k r) v v).re at h
  rw [← herm_conj u v, norm_star] at h
  rw [sq]; exact h
end GlobalTheory.Amp.ExtPow
