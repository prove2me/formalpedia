-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.lA_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:18:54.438293+00:00
-- url     : https://prove2.me/submissions/60358f3f-1730-4bb9-869d-20a660e4e91b

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_62.hex_fa.Thm_Formalism_MainNotions_BesselShellMomentBounds_len_le_lA
import Theorems.hex_fa.hex_e4.Thm_Formalism_MainNotions_BesselShellMomentBounds_T_le_lA_sq
import Theorems.hex_82.hex_48.Thm_Formalism_MainNotions_BesselShellMomentBounds_Hpk_det_unit
import Theorems.hex_09.hex_bd.Thm_Formalism_MainNotions_BesselShellMomentBounds_lA_nonneg
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8d.hex_22.Thm_Formalism_QuantumDeterminants_unitary_group_holds
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.S.Pv.Frames
variable {k r : ℕ}
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z) (hT : 0 < Tz k r z)
    (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (hg : g ∈ UH (Hpk k r)) (a : Fin (r + 1)) :
    0 < lA k r z g a := by
  by_cases ha : (a : ℕ) < r
  · refine lt_of_lt_of_le ?_ (len_le_lA z g a)
    have hgu : IsUnit g.det := ((unitary_group_holds _ (Hpk k r) (Hpk_det_unit k r)).2.2 g hg).1
    have hcl : IsClosed (Submodule.span ℂ (yv k r z g '' {b | b < a}) :
        Set (EuclideanSpace ℂ (Fin (2 * r + k + 1)))) := Submodule.closed_of_finiteDimensional _
    refine (hcl.notMem_iff_infDist_pos ⟨0, Submodule.zero_mem _⟩).mp ?_
    intro hmem
    have key : ∀ x ∈ Submodule.span ℂ (yv k r z g '' {b | b < a}),
        (g *ᵥ WithLp.ofLp x) (eI k r ⟨a, ha⟩) = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨b, hb, rfl⟩ := hx
        have hb' : (b : ℕ) < a := hb
        have hbr : (b : ℕ) < r := by omega
        show (g *ᵥ (g⁻¹ *ᵥ fvec k r z b)) _ = 0
        rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hgu, one_mulVec]
        simp only [fvec, dif_pos hbr, bvec]
        rw [Pi.single_apply, if_neg]
        intro h
        have := congrArg Fin.val h
        simp only [eI] at this
        omega
      | zero => simp
      | add x y _ _ hx hy =>
        show (g *ᵥ (WithLp.ofLp x + WithLp.ofLp y)) _ = 0
        rw [mulVec_add, Pi.add_apply, hx, hy, add_zero]
      | smul c x _ hx =>
        show (g *ᵥ (c • WithLp.ofLp x)) _ = 0
        rw [mulVec_smul, Pi.smul_apply, hx, smul_zero]
    have h1 := key _ hmem
    have h2 : (g *ᵥ WithLp.ofLp (yv k r z g a)) (eI k r ⟨a, ha⟩) = 1 := by
      show (g *ᵥ (g⁻¹ *ᵥ fvec k r z a)) _ = 1
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hgu, one_mulVec]
      simp only [fvec, dif_pos ha, bvec]
      rw [Pi.single_apply, if_pos rfl]
    rw [h1] at h2
    exact zero_ne_one h2
  · have ha' : a = Fin.last r := by
      apply Fin.ext; have := a.isLt; simp only [Fin.val_last]; omega
    subst ha'
    have h := T_le_lA_sq z hz g hg
    have h0 := lA_nonneg z g (Fin.last r)
    rcases h0.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at h; norm_num at h; linarith
end Formalism.MainNotions.BesselShellMomentBounds
