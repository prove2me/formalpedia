-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.rank_equality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:49:50.035992+00:00
-- url     : https://prove2.me/submissions/789e15d6-7d06-4967-b74f-2ee3c3535455

import Definitions.hex_ea.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HodgeTateSurjectivePositiveDim
import Definitions.hex_dc.hex_91.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_HodgeTateDimensionEquality
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_e5.hex_3a.Thm_GroundTheory_LocalField_WeilGroup_coe_inertiaEquiv_apply
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_91.hex_9d.Thm_GroundTheory_LocalField_WeilGroup_toGal_mk
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_54.hex_36.Thm_GroundTheory_LocalField_coe_integerAlgEquivOfAlgEquiv_apply
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_6e.hex_c4.Thm_GroundTheory_LocalField_herbrandPhiOrderIso_apply
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_9c.hex_68.Thm_GroundTheory_LocalField_herbrandPsi_zero
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_54.hex_03.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi
import Theorems.hex_d8.hex_72.Thm_GroundTheory_LocalField_upperRamificationGroup_zero
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_8f.hex_b8.Thm_GroundTheory_PAdicHodge_NormTower_Fam_one_val
import Theorems.hex_93.hex_69.Thm_GroundTheory_PAdicHodge_NormTower_Fam_zero_val
import Theorems.hex_7e.hex_26.Thm_GroundTheory_PAdicHodge_NormTower_N_one
import Theorems.hex_4e.hex_a8.Thm_GroundTheory_PAdicHodge_NormTower_N_zero
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_8c.hex_ba.Thm_GroundTheory_PAdicHodge_nrm_eq_zero
import Theorems.hex_3e.hex_d6.Thm_GroundTheory_PAdicHodge_nrm_neg
import Theorems.hex_37.hex_38.Thm_GroundTheory_PAdicHodge_nrm_one
import Theorems.hex_7c.hex_36.Thm_GroundTheory_PAdicHodge_nrm_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_b4.hex_89.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.Abstract.coe_conjHom
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.Abstract.limitConj_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.WeilGroup.coe_inertiaEquiv_apply
attribute [local simp] GroundTheory.LocalField.WeilGroup.toGal_mk
attribute [local simp] GroundTheory.LocalField.abelianRestrict_mk
attribute [local simp] GroundTheory.LocalField.coe_conjUnits
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_integerAlgEquivOfAlgEquiv_apply
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhiOrderIso_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhi_herbrandPsi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_herbrandPhi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_zero
attribute [local simp] GroundTheory.LocalField.integerToCompleted_apply
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldData_val
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_val
attribute [local simp] GroundTheory.LocalField.lowerIndex_inv
attribute [local simp] GroundTheory.LocalField.lowerIndex_one
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.ramificationQuotientToUnits_mk
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_herbrandPhi
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_zero
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.one_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.zero_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_one
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_zero
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_eq_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_neg
attribute [local simp] GroundTheory.PAdicHodge.nrm_one
attribute [local simp] GroundTheory.PAdicHodge.nrm_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
attribute [local simp] P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution : HodgeTateDimensionEquality := by
  intro l _ K _ P M n hS hV hI hJ
  classical
  have hfd : ∀ a, FiniteDimensional K (Hdg M.q a n) := fun a => (P.fin M hS a n).1
  let m : ℕ → ℕ := fun a => Module.finrank K (Hdg M.q a n)
  let bH : ∀ a, Module.Basis (Fin (m a)) K (Hdg M.q a n) := fun a => Module.finBasis K _
  let bV := Module.finBasis ℚ_[l] (M.V n)
  let ι := Σ a : Fin (n + 1), Fin (m a)
  have hcard : Fintype.card ι = ∑ a ∈ Finset.range (n + 1), m a := by
    simp only [ι, Fintype.card_sigma, Fintype.card_fin]
    exact Fin.sum_univ_eq_sum_range (fun a => m a) (n + 1)
  have hdual : ∀ a (v : M.V n) (φ : Module.Dual K (Hdg M.q a n)),
      P.h M a n v φ = ∑ s, kC K (φ (bH a s)) * P.h M a n v ((bH a).coord s) := by
    intro a v φ
    conv_lhs => rw [← (bH a).sum_dual_apply_smul_coord φ]
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => P.lin' M a n _ v _
  have hexp : ∀ a (v : M.V n) (φ : Module.Dual K (Hdg M.q a n)),
      P.h M a n v φ = ∑ i, qC l (bV.repr v i) * P.h M a n (bV i) φ := by
    intro a v φ
    conv_lhs => rw [← bV.sum_repr v]
    rw [map_sum, AddMonoidHom.finsetSum_apply]
    exact Finset.sum_congr rfl fun i _ => P.lin M a n _ _ φ
  have h1 : Module.finrank ℚ_[l] (M.V n) ≤ Fintype.card ι := by
    let r : Fin (Module.finrank ℚ_[l] (M.V n)) → (ι → ℂ_[l]) :=
      fun i p => P.h M p.1 n (bV i) ((bH p.1).coord p.2)
    have hr : LinearIndependent ℂ_[l] r := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg' : ∀ (a : Fin (n + 1)) s, ∑ i, g i * P.h M a n (bV i) ((bH a).coord s) = 0 := by
        intro a s
        have := congrFun hg ⟨a, s⟩
        simpa [r, Finset.sum_apply] using this
      have hz := hI bV g ?_
      · intro i; exact congrFun hz i
      intro a φ
      by_cases ha : n < a
      · have := (P.fin M hS a n).2 ha
        have h0 : φ = 0 := by
          ext x
          simp [Subsingleton.elim x 0]
        subst h0
        simp
      · have key : ∀ s, ∑ i, g i * P.h M a n (bV i) ((bH a).coord s) = 0 :=
          fun s => hg' ⟨a, Nat.lt_succ_of_le (not_lt.1 ha)⟩ s
        calc ∑ i, g i * P.h M a n (bV i) φ
            = ∑ i, ∑ s, kC K (φ (bH a s)) * (g i * P.h M a n (bV i) ((bH a).coord s)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hdual, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              ring
          _ = ∑ s, kC K (φ (bH a s)) * ∑ i, g i * P.h M a n (bV i) ((bH a).coord s) := by
              rw [Finset.sum_comm]
              simp_rw [Finset.mul_sum]
          _ = 0 := by simp [key]
    have := hr.fintype_card_le_finrank
    simpa [Module.finrank_fintype_fun_eq_card] using this
  have h2 : Fintype.card ι ≤ Module.finrank ℚ_[l] (M.V n) := by
    let c : ι → (Fin (Module.finrank ℚ_[l] (M.V n)) → ℂ_[l]) :=
      fun p i => P.h M p.1 n (bV i) ((bH p.1).coord p.2)
    have hc : LinearIndependent ℂ_[l] c := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg' : ∀ i, ∑ p : ι, g p * P.h M p.1 n (bV i) ((bH p.1).coord p.2) = 0 := by
        intro i
        have := congrFun hg i
        simpa [c, Finset.sum_apply] using this
      let z : ∀ a, Fin (m a) → ℂ_[l] := fun a s => if h : a < n + 1 then g ⟨⟨a, h⟩, s⟩ else 0
      have e : ∀ i, ∑ a ∈ Finset.range (n + 1), ∑ s, z a s * P.h M a n (bV i) ((bH a).coord s) = 0 := by
        intro i
        rw [Finset.sum_range, ← hg' i, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => ?_
        simp only [z]
        rw [dif_pos a.isLt]
      have hz := hJ bH z ?_
      · rintro ⟨⟨a, ha⟩, s⟩
        have := congrFun (hz a (Nat.lt_succ_iff.1 ha)) s
        simp only [z, dif_pos ha] at this
        exact this
      intro v
      calc ∑ a ∈ Finset.range (n + 1), ∑ s, z a s * P.h M a n v ((bH a).coord s)
          = ∑ a ∈ Finset.range (n + 1), ∑ s, ∑ i,
              qC l (bV.repr v i) * (z a s * P.h M a n (bV i) ((bH a).coord s)) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => ?_
            rw [hexp, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
        _ = ∑ a ∈ Finset.range (n + 1), ∑ i, ∑ s,
              qC l (bV.repr v i) * (z a s * P.h M a n (bV i) ((bH a).coord s)) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ i, ∑ a ∈ Finset.range (n + 1), ∑ s,
              qC l (bV.repr v i) * (z a s * P.h M a n (bV i) ((bH a).coord s)) := Finset.sum_comm
        _ = ∑ i, qC l (bV.repr v i) * ∑ a ∈ Finset.range (n + 1), ∑ s,
              z a s * P.h M a n (bV i) ((bH a).coord s) := by
            simp_rw [Finset.mul_sum]
        _ = 0 := by simp [e]
    have := hc.fintype_card_le_finrank
    simpa [Module.finrank_fintype_fun_eq_card] using this
  have := le_antisymm h1 h2
  rw [this, hcard]
end CrystallineSemistableComparison.Onto
