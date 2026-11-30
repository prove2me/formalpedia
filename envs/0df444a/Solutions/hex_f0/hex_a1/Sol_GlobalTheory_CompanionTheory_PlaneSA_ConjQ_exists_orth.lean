-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.ConjQ.exists_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:50:39.921761+00:00
-- url     : https://prove2.me/submissions/a3ca07b8-3906-4a13-9ec2-8c708f8489ad

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_72.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionNormOneConjugate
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.ConjQ
variable {F K : Type} [Field F] [Field K] [Algebra F K] {d β : F}
namespace GlobalTheory.CompanionTheory.PlaneSA.ConjQ
theorem _root_.solution (h2 : (2 : K) ≠ 0) (hd : algebraMap F K d ≠ 0) (hβ : algebraMap F K β ≠ 0)
    (b : Q d β K) (hb : qn b - b.re ^ 2 ≠ 0) :
    ∃ z : Q d β K, z.re = 0 ∧ qn z ≠ 0 ∧
      algebraMap F K d * z.imI * b.imI + algebraMap F K β * z.imJ * b.imJ -
        algebraMap F K d * algebraMap F K β * z.imK * b.imK = 0 := by
  set a := algebraMap F K d with ha
  set c := algebraMap F K β with hc
  by_cases hA : a * b.imI ^ 2 + c * b.imJ ^ 2 = 0
  · by_cases hB : b.imI ^ 2 - c * b.imK ^ 2 = 0
    · by_cases hC : b.imJ ^ 2 - a * b.imK ^ 2 = 0
      · exfalso
        have hk : 2 * (a * c * b.imK ^ 2) = 0 := by
          linear_combination hA - a * hB - c * hC
        have hk2 : a * c * b.imK ^ 2 = 0 := (mul_eq_zero.1 hk).resolve_left h2
        apply hb
        simp only [qn, ← ha, ← hc]
        linear_combination hk2 - hA
      · refine ⟨⟨0, 0, a * b.imK, b.imJ⟩, rfl, ?_, ?_⟩
        · simp only [qn, ← ha, ← hc]
          intro h
          have : a * c * (b.imJ ^ 2 - a * b.imK ^ 2) = 0 := by linear_combination h
          exact hC ((mul_eq_zero.1 this).resolve_left (mul_ne_zero hd hβ))
        · simp only [← ha, ← hc]; ring
    · refine ⟨⟨0, c * b.imK, 0, b.imI⟩, rfl, ?_, ?_⟩
      · simp only [qn, ← ha, ← hc]
        intro h
        have : a * c * (b.imI ^ 2 - c * b.imK ^ 2) = 0 := by linear_combination h
        exact hB ((mul_eq_zero.1 this).resolve_left (mul_ne_zero hd hβ))
      · simp only [← ha, ← hc]; ring
  · refine ⟨⟨0, c * b.imJ, -(a * b.imI), 0⟩, rfl, ?_, ?_⟩
    · simp only [qn, ← ha, ← hc]
      intro h
      have : a * c * (a * b.imI ^ 2 + c * b.imJ ^ 2) = 0 := by linear_combination -h
      exact hA ((mul_eq_zero.1 this).resolve_left (mul_ne_zero hd hβ))
    · simp only [← ha, ← hc]; ring
end GlobalTheory.CompanionTheory.PlaneSA.ConjQ
