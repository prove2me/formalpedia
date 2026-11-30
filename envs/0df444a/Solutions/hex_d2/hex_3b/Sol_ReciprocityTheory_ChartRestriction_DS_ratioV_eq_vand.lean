-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.ratioV_eq_vand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:17:20.916541+00:00
-- url     : https://prove2.me/submissions/092ed56d-dca0-4568-9833-37802bccad38

import Definitions.hex_8e.hex_de.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdDefs
import Definitions.hex_51.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdSubLtEqFactorial
import Theorems.hex_c3.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_vand_pos
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {μ : Fin n → ℝ} (hμ : StrictAnti μ) (s : Fin n) :
    ratioV μ s = Vand (μ + Pi.single s 1) / Vand μ := by
  have hne : ∀ a b : Fin n, a ≠ b → μ a - μ b ≠ 0 := fun a b h => sub_ne_zero.mpr (hμ.injective.ne h)
  have hV : Vand μ ≠ 0 := (vand_pos hμ).ne'
  have hfac : ∀ a ∈ (univ : Finset (Fin n)), ∀ b ∈ univ.filter (fun b : Fin n => a < b),
      (μ + Pi.single s (1 : ℝ) : Fin n → ℝ) a - (μ + Pi.single s (1 : ℝ) : Fin n → ℝ) b =
        (μ a - μ b) * ((if a = s then (μ s + 1 - μ b) / (μ s - μ b) else 1) *
          (if b = s then (μ s + 1 - μ a) / (μ s - μ a) else 1)) := by
    intro a _ b hb
    have hab : a < b := (Finset.mem_filter.mp hb).2
    have hab' : a ≠ b := ne_of_lt hab
    by_cases ha : a = s
    · subst ha
      have h1 : μ a - μ b ≠ 0 := hne a b hab'
      rw [if_pos rfl, if_neg hab'.symm, mul_one]
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hab'.symm, add_zero]
      field_simp <;> ring
    · by_cases hb' : b = s
      · subst hb'
        have h2 : μ b - μ a ≠ 0 := hne b a hab'.symm
        rw [if_neg ha, if_pos rfl, one_mul]
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne ha, add_zero]
        field_simp <;> ring
      · rw [if_neg ha, if_neg hb', mul_one, mul_one]
        simp only [Pi.add_apply, Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hb', add_zero]
  rw [eq_div_iff hV]
  have hsplit : Vand (μ + Pi.single s 1) = Vand μ *
      ((∏ a : Fin n, ∏ b ∈ univ.filter (fun b : Fin n => a < b),
          (if a = s then (μ s + 1 - μ b) / (μ s - μ b) else 1)) *
        ∏ a : Fin n, ∏ b ∈ univ.filter (fun b : Fin n => a < b),
          (if b = s then (μ s + 1 - μ a) / (μ s - μ a) else 1)) := by
    unfold Vand
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun a ha => ?_)
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun b hb => hfac a ha b hb)
  have hA : (∏ a : Fin n, ∏ b ∈ univ.filter (fun b : Fin n => a < b),
          (if a = s then (μ s + 1 - μ b) / (μ s - μ b) else 1)) =
        ∏ b ∈ univ.filter (fun b : Fin n => s < b), (μ s + 1 - μ b) / (μ s - μ b) := by
    rw [Finset.prod_eq_single s]
    · exact Finset.prod_congr rfl (fun b _ => if_pos rfl)
    · intro a _ ha
      exact Finset.prod_eq_one (fun b _ => if_neg ha)
    · intro h
      exact absurd (Finset.mem_univ s) h
  have hB : (∏ a : Fin n, ∏ b ∈ univ.filter (fun b : Fin n => a < b),
          (if b = s then (μ s + 1 - μ a) / (μ s - μ a) else 1)) =
        ∏ a ∈ univ.filter (fun a : Fin n => a < s), (μ s + 1 - μ a) / (μ s - μ a) := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl (fun a _ => ?_)
    rw [Finset.prod_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hsplit, hA, hB]
  unfold ratioV
  rw [← Finset.prod_filter_mul_prod_filter_not (univ.erase s) (fun x => x < s)]
  have e1 : (univ.erase s).filter (fun x => x < s) = univ.filter (fun x : Fin n => x < s) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
  have e2 : (univ.erase s).filter (fun x => ¬ x < s) = univ.filter (fun x : Fin n => s < x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h.2 (Ne.symm h.1), fun h => ⟨ne_of_gt h, le_of_lt h⟩⟩
  rw [e1, e2]
  ring
end ReciprocityTheory.ChartRestriction.DS
