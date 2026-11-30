-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.segForm_bilin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:21:58.091805+00:00
-- url     : https://prove2.me/submissions/451619d2-ce83-4673-8db1-b484aeef4e45

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_7a.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PartnersFactorsOfKernelSmith
import Theorems.hex_fb.hex_3b.Thm_Formalism_MainNotions_ColumnSystems_Pf_segForm_eq_sum
import Theorems.hex_ff.hex_b4.Thm_Formalism_MainNotions_ColumnSystems_Pf_fock_bilin
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (p r : ℕ) {s : ℕ} (S : SegData s) (T : Finset (SegBlock s r)) {n : ℕ}
    (al be : Fin n → SegVs O r s S.t) (hT : ∀ i b, b ∉ T → al i b = 0) (a η : Fin n → O) :
    segForm O p r S (∑ i, a i • al i) (∑ i, η i • be i) =
      ∑ i, ∑ l, algebraMap O (KK O) (a i * η l) * segForm O p r S (al i) (be l) := by
  have h0 : ∀ b, b ∉ T → (∑ i, a i • al i) b = 0 := fun b hb => by
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [Pi.smul_apply, hT i b hb, smul_zero]
  rw [segForm_eq_sum p r S T _ _ h0]
  have e1 : ∀ i l, segForm O p r S (al i) (be l) =
      ∑ b ∈ T, ((specConst p S b : ℕ) : KK O) * fock (al i b) (be l b) := fun i l =>
    segForm_eq_sum p r S T _ _ (hT i)
  simp only [e1]
  have key : ∀ b, fock ((∑ i, a i • al i) b) ((∑ i, η i • be i) b) =
      ∑ i, ∑ l, algebraMap O (KK O) (a i * η l) * fock (al i b) (be l b) := fun b => by
    rw [Finset.sum_apply, Finset.sum_apply]
    simp only [Pi.smul_apply]
    exact fock_bilin (fun i => al i b) (fun l => be l b) a η
  calc ∑ b ∈ T, ((specConst p S b : ℕ) : KK O) * fock ((∑ i, a i • al i) b) ((∑ i, η i • be i) b)
      = ∑ b ∈ T, ∑ i, ∑ l, algebraMap O (KK O) (a i * η l) *
          (((specConst p S b : ℕ) : KK O) * fock (al i b) (be l b)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [key b, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ i, ∑ b ∈ T, ∑ l, algebraMap O (KK O) (a i * η l) *
          (((specConst p S b : ℕ) : KK O) * fock (al i b) (be l b)) := Finset.sum_comm
    _ = ∑ i, ∑ l, ∑ b ∈ T, algebraMap O (KK O) (a i * η l) *
          (((specConst p S b : ℕ) : KK O) * fock (al i b) (be l b)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]
end Formalism.MainNotions.ColumnSystems.Pf
