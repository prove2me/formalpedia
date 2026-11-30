-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselHermitian.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:58:30.749139+00:00
-- url     : https://prove2.me/submissions/d3fefb17-d68b-43a0-80d2-9d70a444458a

import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_ab.hex_16.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeHerm
import Theorems.hex_d6.hex_1d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselHermitian_inner_move_sig
import Theorems.hex_66.hex_2a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselHermitian_inner_move_pi
import Theorems.hex_d6.hex_c2.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselHermitian_psiD_conj__51f9deb6d022
import Theorems.hex_5c.hex_37.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselHermitian_psiD_inv__3919a8e32093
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
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.BesselHermitian
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
  (D : RealPlaceData k r Wp Wp) (X : SigData k r)
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.BesselHermitian
theorem _root_.solution (hCG : ClosedG) (hCW : ClosedW) (hCN : ClosedN) (hUN : UWNormal) (hEA : EllAdd)
    (u u' : X.Hs) {p : Mt k r × Mt k r} (hp : p ∈ SSh D.z) :
    beInt D X u' u (Ivh p) = ContinuousLinearMap.adjoint (beInt D X u u' p) := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  obtain ⟨hH, hN⟩ := hp
  have eH : (Matrix.of (Ivh p).1 : Mat k r) = (Matrix.of p.1 : Mat k r)⁻¹ := rfl
  have eN : (Matrix.of (Ivh p).2 : Mat k r) =
      (Matrix.of p.1 : Mat k r)⁻¹ * (Matrix.of p.2 : Mat k r)⁻¹ * ((Matrix.of p.1 : Mat k r)⁻¹)⁻¹ := rfl
  simp only [beInt, eH, eN]
  generalize (Matrix.of p.1 : Mat k r) = H at hH ⊢
  generalize (Matrix.of p.2 : Mat k r) = N at hN ⊢
  have hHu : IsUnit H.det := (hCW k r D.z).unit _ hH
  have hHi : H⁻¹ ∈ UWset k r D.z := (hCW k r D.z).inv_mem _ hH
  have hNi : N⁻¹ ∈ Nset k r := (hCN k r).inv_mem _ hN
  have hHH : H⁻¹⁻¹ = H := Matrix.nonsing_inv_nonsing_inv H hHu
  have hNH : N * H ∈ GV k r := (hCG k r).mul_mem _ hN.1 _ hH.1
  have hs : H⁻¹ * N⁻¹ * H⁻¹⁻¹ * H⁻¹ = (N * H)⁻¹ := by
    rw [hHH, Matrix.mul_assoc, Matrix.mul_nonsing_inv H hHu, Matrix.mul_one, Matrix.mul_inv_rev]
  have hps : psiD D (H⁻¹ * N⁻¹ * H⁻¹⁻¹) = star (psiD D N) := by
    rw [psiD_conj' D hUN hHi hNi, psiD_inv' D hEA hCN hN]
  have hmc : starRingEnd ℂ (mc X u' u (N * H)⁻¹) = mc X u u' (N * H) := by
    unfold mc
    rw [inner_conj_symm, inner_move_sig X hCG ((hCG k r).inv_mem _ hNH),
      Matrix.nonsing_inv_nonsing_inv _ ((hCG k r).unit _ hNH)]
  rw [hs, hps, hHH]
  simp only [ContinuousLinearMap.smul_apply, inner_smul_left, inner_smul_right, star_star]
  rw [inner_move_pi D hCW hH x y, map_mul, hmc]
  rfl
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselHermitian
