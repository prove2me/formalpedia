-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition.secondNormal_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:14:26.748018+00:00
-- url     : https://prove2.me/submissions/22f759af-b9d9-48ec-932c-0efd664c3cdd

import Mathlib
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
import Definitions.hex_e6.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_SecondNormalTransport
import Theorems.hex_f5.hex_8d.Thm_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_hswap
import Theorems.hex_78.hex_bf.Thm_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_e_X
import Theorems.hex_c0.hex_eb.Thm_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_z_X
import Theorems.hex_6c.hex_42.Thm_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_xplus_dec
import Theorems.hex_6f.hex_80.Thm_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_xplus_mem
import Theorems.hex_68.hex_ac.Thm_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_zz_ne
import Theorems.hex_5b.hex_2a.Thm_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_zt_mem
import Theorems.hex_5a.hex_31.Thm_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_xplus_le
import Theorems.hex_5a.hex_31.Thm_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_orth_xplus_iff
import Theorems.hex_b9.hex_68.Thm_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_xflag_map
import Theorems.hex_8f.hex_4f.Thm_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_symm_X
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fc.hex_6e.Thm_P2M_PI_UnitaryGroupMassFormula_ScalEquivGen_ylift_MemQ_768ef9a7fe5d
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
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {Λ : Submodule (𝓞 E) S.V} {r : ℕ} {T T' : E} {F : LFlag S r T} {F' F'' : LFlag S r T'}
  {β : S.V ≃ₗ[E] S.V}
variable (hΛ : Submodule.IsLattice E Λ) (hz : F.zt = F.fl.z) (hz' : F'.zt = F'.fl.z) (hz'' : F''.zt = F''.fl.z)
include hΛ hz hz' hz''
namespace Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition
theorem _root_.solution (hT' : T' ≠ 0) (hi : β ∈ Formalism.HermitianLatticesTheory.isom S.hT) (hβe : ∀ b, β (F'.fl.e b) = F''.fl.e b)
    (hβz : β F'.fl.z = F''.fl.z) (hTh : Th'' Λ F F' F'' β = Hp Λ F F'') (hSc : IsScalar Λ F F' F'' β)
    {x₁ : S.V} (hx : x₁ ∈ Xplus F) (he : ∀ b, S.hT x₁ (F'.fl.e b) = 0) (hzx : S.hT x₁ F'.fl.z = 1) :
    ∃ x₂ ∈ Xplus F, (∀ b, S.hT x₂ (F''.fl.e b) = 0) ∧ S.hT x₂ F''.fl.z = 1 ∧ β.symm x₂ - x₁ ∈ Xsp F' := by
  have hzz := zz_ne F'.fl hT'
  set c : E := (S.hT F'.fl.z F'.fl.z)⁻¹ with hc
  set y : S.V := x₁ - c • F'.fl.z with hy
  have hyU : y ∈ UUE Λ F F' :=
    Submodule.sub_mem _ (xplus_le hΛ F F' hz hx)
      (Submodule.smul_mem _ _ (hz' ▸ (zt_mem (Λ := Λ) F F').2))
  have hyO : y ∈ orth S (Xplus F') := by
    rw [orth_xplus_iff]
    refine ⟨fun b => ?_, ?_⟩
    · rw [hy, map_sub, map_smul, hswap, he b, F'.fl.z_orth b, star_zero, smul_zero, sub_zero]
    · rw [hy, map_sub, map_smul, hswap, hzx, star_one, smul_eq_mul, hc, inv_mul_cancel₀ hzz, sub_self]
  have hy' : y ∈ Ylift' Λ F F' := ⟨hyU, hyO⟩
  have hby : β y ∈ UUE Λ F F'' := PI.UnitaryGroupMassFormula.ScalEquivGen.ylift'MemQ hi (xflag_map hβe) hTh hy'
  have hyO' := (orth_xplus_iff F').1 hyO
  have hbyO : β y ∈ orth S (Xplus F'') := by
    rw [orth_xplus_iff]
    refine ⟨fun b => ?_, ?_⟩
    · rw [← hβe b, hi]; exact hyO'.1 b
    · rw [← hβz, hi]; exact hyO'.2
  have hby' : β y ∈ Ylift' Λ F F'' := ⟨hby, hbyO⟩
  obtain ⟨a, ξ, hξ, hxe⟩ := xplus_dec F.fl hx
  have hsg : SgRel F F' 0 y (-a) c := by
    refine ⟨-ξ, Submodule.neg_mem _ hξ, 0, Submodule.zero_mem _, ?_⟩
    rw [hz, hz', hy, hxe, neg_smul]
    abel
  have h0 : (0 : S.V) - 0 ∈ Xsp F := by simp
  have h0' : β y - β y ∈ Xsp F'' := by rw [sub_self]; exact Submodule.zero_mem _
  obtain ⟨x₃, hx₃, x'', hx'', h3⟩ :=
    (hSc 0 (Submodule.zero_mem _) 0 (Submodule.zero_mem _) y hy' (β y) hby' h0 h0' (-a) c).1 hsg
  rw [hz, hz''] at h3
  have hx2 : a • F.fl.z + -x₃ = β y + c • F''.fl.z + x'' := by
    have h4 : β y = -((-a) • F.fl.z + x₃ + (c • F''.fl.z + x'')) := by rw [← h3]; abel
    rw [h4, neg_smul]; abel
  refine ⟨a • F.fl.z + -x₃, xplus_mem F.fl a (Submodule.neg_mem _ hx₃), ?_⟩
  have hzz'' : S.hT F''.fl.z F''.fl.z = S.hT F'.fl.z F'.fl.z := by rw [← hβz, hi]
  have k1 : ∀ b, S.hT (F''.fl.e b) (a • F.fl.z + -x₃) = 0 := by
    intro b
    rw [hx2, map_add, map_add, map_smul, (orth_xplus_iff F'').1 hbyO |>.1 b, F''.fl.z_orth b,
      e_X F''.fl b hx'', smul_zero, zero_add, add_zero]
  have k2 : S.hT F''.fl.z (a • F.fl.z + -x₃) = 1 := by
    rw [hx2, map_add, map_add, map_smul, (orth_xplus_iff F'').1 hbyO |>.2, z_X F''.fl hx'', hzz'', smul_eq_mul,
      hc, inv_mul_cancel₀ hzz, zero_add, add_zero]
  refine ⟨fun b => ?_, ?_, ?_⟩
  · rw [hswap, k1 b, star_zero]
  · rw [hswap, k2, star_one]
  · have hs : β.symm F''.fl.z = F'.fl.z := by rw [← hβz]; simp
    rw [hx2, map_add, map_add, map_smul, LinearEquiv.symm_apply_apply, hs, hy]
    have : x₁ - c • F'.fl.z + c • F'.fl.z + β.symm x'' - x₁ = β.symm x'' := by abel
    rw [this]
    exact symm_X hβe hx''
end Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition
