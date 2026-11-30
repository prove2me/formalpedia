-- Prove2me | solution 1 for Formalism.L2.KerInert.Jet.hur_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:00:59.234496+00:00
-- url     : https://prove2.me/submissions/9351ee24-f186-42f8-bf32-046519819cac

import Mathlib
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_3b.hex_21.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementZ
import Definitions.hex_d1.hex_71.Def_Formalism_LocalToGlobal_InertKernelTheory_Adm11OfBeProp
import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
import Definitions.hex_44.hex_75.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_WittTeichmullerRoot
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_88.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_DegreeLeOfMemAntidiagonal
import Definitions.hex_4c.hex_7f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HurwitzSubstituteTwoSeries
import Theorems.hex_a7.hex_25.Thm_Formalism_L2_KerInert_Jet_hur_cc
import Theorems.hex_d7.hex_61.Thm_Formalism_L2_KerInert_Jet_hur_of_closed
import Theorems.hex_46.hex_a4.Thm_Formalism_L2_KerInert_Jet_hur_C
import Theorems.hex_c7.hex_56.Thm_Formalism_L2_KerInert_Jet_hur_pderiv
import Theorems.hex_aa.hex_4d.Thm_Formalism_L2_KerInert_Jet_hur_mul
import Theorems.hex_20.hex_65.Thm_Formalism_L2_KerInert_Jet_cc_subst
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_47.hex_87.Thm_Formalism_G_LogCR_pderiv_subst
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e7.hex_ef.Thm_Formalism_L2_Th1_C_IntegralMvPolynomialLemmas_pderiv_subst
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Jet
open MvPowerSeries Finset
variable {K : Type*} [Field K] {σ : Type*}
variable (R : Subring K)
namespace Formalism.L2.KerInert.Jet
theorem _root_.solution {τ : Type*} [DecidableEq σ] [DecidableEq τ] [Fintype σ] [Finite τ]
    {a : σ → MvPowerSeries τ K} (ha0 : ∀ j, constantCoeff (a j) = 0) (ha : ∀ j, Hur R (a j))
    {g : MvPowerSeries σ K} (hg : Hur R g) : Hur R (subst a g) := by
  let S : AddSubgroup (MvPowerSeries τ K) :=
    AddSubgroup.closure {h | ∃ g b, Hur R g ∧ Hur R b ∧ h = subst a g * b}
  have h0 : ∀ h ∈ S, constantCoeff h ∈ R := by
    intro h hh
    induction hh using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨g, b, hg, hb, rfl⟩ := hx
      rw [map_mul, cc_subst ha0]
      exact R.mul_mem (hur_cc R hg) (hur_cc R hb)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact R.add_mem hx hy
    | neg x _ hx => rw [map_neg]; exact R.neg_mem hx
  have hd : ∀ h ∈ S, ∀ i, pderiv K i h ∈ S := by
    intro h hh i
    induction hh using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨g, b, hg, hb, rfl⟩ := hx
      have e : pderiv K i (subst a g * b) = subst a g * pderiv K i b +
          ∑ j, subst a (pderiv K j g) * (pderiv K i (a j) * b) := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Formalism.G.LogCR.pderiv_subst ha0, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [e]
      refine S.add_mem (AddSubgroup.subset_closure ⟨g, _, hg, hur_pderiv R hb i, rfl⟩) (S.sum_mem fun j _ => ?_)
      exact AddSubgroup.subset_closure ⟨_, _, hur_pderiv R hg j, hur_mul R (hur_pderiv R (ha j) i) hb, rfl⟩
    | zero => rw [map_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | neg x _ hx => rw [map_neg]; exact S.neg_mem hx
  have hmem : subst a g * 1 ∈ S :=
    AddSubgroup.subset_closure ⟨g, 1, hg, by rw [← map_one (C (σ := τ) (R := K))]; exact hur_C R R.one_mem, rfl⟩
  have key := hur_of_closed R (S : Set (MvPowerSeries τ K)) h0 hd
  have := key _ hmem
  simpa using this
end Formalism.L2.KerInert.Jet
