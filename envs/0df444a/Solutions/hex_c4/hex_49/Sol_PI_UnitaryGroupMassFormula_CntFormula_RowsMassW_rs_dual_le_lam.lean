-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.rs_dual_le_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:58:36.3176+00:00
-- url     : https://prove2.me/submissions/3f369b98-64af-424f-8cf1-275721a0cd93

import Mathlib
import Definitions.hex_76.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LatticeFlagExists
import Definitions.hex_87.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CoordLInjective
import Definitions.hex_aa.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LatticeUnimodular
import Theorems.hex_83.hex_75.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rs_mem_one_iff
import Theorems.hex_a8.hex_f0.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rs_fone_iff
import Theorems.hex_59.hex_5a.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rs_mem_dual
import Theorems.hex_cd.hex_c5.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rs_mem_dualW
import Theorems.hex_b7.hex_28.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rs_int_star
import Theorems.hex_00.hex_9c.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rs_smul_f_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero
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


section
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Unimod
variable {D : D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {f : Fin D.R.rS → (VS D).V}
  {M : Submodule (𝓞 D.host.E) (WbQ D F0)}
private theorem mem_lamC_iff {v : (VS D).V} : v ∈ lamC D F0 f M ↔
    ((∀ a, star ((VS D).hT (F0.e a) v) ∈ (aaI D a)⁻¹) ∧
      (∃ w : perpS (VS D) F0.X, (w : (VS D).V) = vPr D F0 f v ∧
        (Submodule.Quotient.mk w : WbQ D F0) ∈ M) ∧
      ∀ a, (VS D).hT (f a) (vPr D F0 f v) ∈ aaI D a) := Iff.rfl
private theorem hs_lemma_2 (x z : (VS D).V) : star ((VS D).hT x z) = (VS D).hT z x := by
  have h := (VS D).herm.eq x z
  first
    | exact h
    | rwa [starRingEnd_apply] at h
private theorem hT_eq_hT_vPr_right_add_sum (x z : (VS D).V) : (VS D).hT x z =
    (VS D).hT x (vPr D F0 f z) + ∑ b, (VS D).hT (F0.e b) z * (VS D).hT x (f b) := by
  simp [vPr, map_sub, map_sum, map_smul]
private theorem mem_perpS_X_of_hT_e_eq_zero (z : (VS D).V) (hz : ∀ b, (VS D).hT (F0.e b) z = 0) :
    z ∈ perpS (VS D) F0.X := by
  have hK : F0.X ≤ LinearMap.ker ((VS D).hT z) := by
    rw [FlagG.X, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← hs_lemma_2, hz b, star_zero]
  intro x hx
  rw [← hs_lemma_2, LinearMap.mem_ker.1 (hK hx), star_zero]
private theorem hT_e_vPr_eq_zero_of_partnerOK (hf : PartnerOK D F0 f) (z : (VS D).V) (b : Fin D.R.rS) :
    (VS D).hT (F0.e b) (vPr D F0 f z) = 0 := by
  simp [vPr, map_sub, map_sum, map_smul, hf.1]
end Unimod
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
end
end

set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {f : Fin D.R.rS → (VS D).V}
  {M : Submodule (𝓞 D.host.E) (WbQ D F0)}
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution (hf : PartnerOK D F0 f) (hM : IsGlueLat (hWb D F0) (zbar D F0) M) :
    Formalism.HermitianLatticesTheory.dual (VS D).hT (lamC D F0 f M) ≤ lamC D F0 f M := by
  intro v hv
  have hv' := rs_mem_dual.1 hv
  have hI0 : ∀ a, aaI D a ≠ 0 := by
    intro a
    have hd : ddS D ≠ 0 := by
      rw [ddS, Ne, FractionalIdeal.coeIdeal_eq_zero]
      first
        | exact Ideal.map_ne_bot_of_ne_bot differentIdeal_ne_bot
        | exact Ideal.map_ne_bot_of_ne_bot (differentIdeal_ne_bot (A := ℤ))
        | (intro h
           rw [Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)] at h
           exact differentIdeal_ne_bot h)
    rw [aaI]
    exact zpow_ne_zero _ hd
  have heX : ∀ a, F0.e a ∈ F0.X := by
    intro a
    rw [FlagG.X]
    exact Submodule.subset_span ⟨a, rfl⟩
  have hfe : ∀ a b, (VS D).hT (f b) (F0.e a) = if a = b then 1 else 0 := by
    intro a b
    rw [← hs_lemma_2 (F0.e a) (f b), hf.1 a b]
    split_ifs <;> simp
  have hxe : ∀ a, ∀ x ∈ aaI D a, x • F0.e a ∈ lamC D F0 f M := by
    intro a x hx
    have hv0 : vPr D F0 f (x • F0.e a) = x • F0.e a := by
      simp [vPr, map_smul, F0.e_iso]
    have hxP : x • F0.e a ∈ perpS (VS D) F0.X :=
      Submodule.smul_mem _ x (mem_perpS_X_of_hT_e_eq_zero _ fun b => F0.e_iso b a)
    refine mem_lamC_iff.2 ⟨fun b => ?_, ⟨⟨x • F0.e a, hxP⟩, hv0.symm, ?_⟩, fun b => ?_⟩
    · rw [map_smul, F0.e_iso, smul_zero, star_zero]; exact fi_zero D _
    · rw [(Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_comap.2 (Submodule.smul_mem _ x (heX a)))]
      exact M.zero_mem
    · rw [hv0, map_smul, hfe a b, smul_eq_mul]
      split_ifs with hab
      · subst hab; simpa using hx
      · rw [mul_zero]; exact fi_zero D _
  have hPerp : vPr D F0 f v ∈ perpS (VS D) F0.X := mem_perpS_X_of_hT_e_eq_zero _ (hT_e_vPr_eq_zero_of_partnerOK hf v)
  have key : ∀ u' : perpS (VS D) F0.X, (Submodule.Quotient.mk u' : WbQ D F0) ∈ M →
      (VS D).hT (u' : (VS D).V) (vPr D F0 f v) ∈ (1 : Submodule (𝓞 D.host.E) D.host.E) := by
    intro u' hy
    obtain ⟨t, ht⟩ : ∃ t : (VS D).V, t = (u' : (VS D).V) - ∑ a, (VS D).hT (f a) u' • F0.e a :=
      ⟨_, rfl⟩
    have ht1 : ∀ b, (VS D).hT (F0.e b) t = 0 := by
      intro b
      rw [ht]
      simp [map_sub, map_sum, map_smul, F0.e_iso, hT_X_perp D F0 (heX b) u'.2]
    have ht3 : ∀ b, (VS D).hT (f b) t = 0 := by
      intro b
      rw [ht]
      simp [map_sub, map_sum, map_smul, hfe]
    have htP : t ∈ perpS (VS D) F0.X := mem_perpS_X_of_hT_e_eq_zero t ht1
    have hvt : vPr D F0 f t = t := by simp [vPr, ht1]
    have hq : (Submodule.Quotient.mk ⟨t, htP⟩ : WbQ D F0) = Submodule.Quotient.mk u' := by
      rw [Submodule.Quotient.eq]
      show t - (u' : (VS D).V) ∈ F0.X
      rw [ht, sub_sub_cancel_left]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (heX a))
    have htL : t ∈ lamC D F0 f M := by
      refine mem_lamC_iff.2 ⟨fun b => ?_, ⟨⟨t, htP⟩, hvt.symm, ?_⟩, fun b => ?_⟩
      · rw [ht1 b, star_zero]; exact fi_zero D _
      · rw [hq]; exact hy
      · rw [hvt, ht3 b]; exact fi_zero D _
    have htf : ∀ b, (VS D).hT t (f b) = 0 := fun b => by
      rw [← hs_lemma_2 (f b) t, ht3 b, star_zero]
    have e1 : (VS D).hT t v = (VS D).hT (u' : (VS D).V) (vPr D F0 f v) := by
      rw [hT_eq_hT_vPr_right_add_sum (F0 := F0) (f := f) t v]
      simp only [htf, mul_zero, Finset.sum_const_zero, add_zero]
      rw [ht]
      simp [LinearMap.map_sub₂, LinearMap.map_sum₂, LinearMap.map_smulₛₗ₂, hT_e_vPr_eq_zero_of_partnerOK hf]
    rw [← e1]
    exact hv' t htL
  have hWM : (Submodule.Quotient.mk ⟨vPr D F0 f v, hPerp⟩ : WbQ D F0) ∈
      Formalism.HermitianLatticesTheory.dual (hWb D F0) M := by
    rw [rs_mem_dualW]
    intro y hy
    induction y using Submodule.Quotient.induction_on with
    | H u' =>
      have e2 : hWb D F0 (Submodule.Quotient.mk u') (Submodule.Quotient.mk ⟨vPr D F0 f v, hPerp⟩) =
          (VS D).hT (u' : (VS D).V) (vPr D F0 f v) := hWbFun_mk D F0 u' ⟨vPr D F0 f v, hPerp⟩
      rw [e2]
      exact key u' hy
  have hU : Formalism.HermitianLatticesTheory.dual (hWb D F0) M = M := hM.2.1
  rw [hU] at hWM
  refine mem_lamC_iff.2 ⟨fun a => ?_, ⟨⟨_, hPerp⟩, rfl, hWM⟩, fun a => ?_⟩
  · rw [FractionalIdeal.mem_inv_iff (hI0 a)]
    intro x hx
    obtain ⟨o, ho⟩ := rs_int_star ((rs_mem_one_iff _).1 (hv' _ (hxe a x hx)))
    rw [rs_fone_iff]
    refine ⟨o, ?_⟩
    rw [ho, LinearMap.map_smulₛₗ₂, starRingEnd_apply, smul_eq_mul, star_mul', star_star, mul_comm]
  · have e3 : (VS D).hT (f a) (vPr D F0 f v) = (VS D).hT (f a) v := by
      rw [hT_eq_hT_vPr_right_add_sum (F0 := F0) (f := f) (f a) v]
      simp [hf.2.1]
    rw [e3, ← inv_inv (aaI D a), FractionalIdeal.mem_inv_iff (inv_ne_zero (hI0 a))]
    intro s hs
    obtain ⟨o, ho⟩ := (rs_mem_one_iff _).1 (hv' _ (rs_smul_f_mem hf hs))
    rw [rs_fone_iff]
    refine ⟨o, ?_⟩
    rw [ho, LinearMap.map_smulₛₗ₂, starRingEnd_apply, star_star, smul_eq_mul, mul_comm]
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
