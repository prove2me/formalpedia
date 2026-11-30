-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.phLeftInv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:53:25.859408+00:00
-- url     : https://prove2.me/submissions/e2be6f85-ff15-4000-a555-0b79d27b8ca9

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Theorems.hex_bb.hex_0f.Thm_Formalism_L2_SG_PoincareInHH_Cut_nfinConj_holds
import Theorems.hex_f6.hex_67.Thm_Formalism_L2_SG_PoincareInHH_Cut_nfinGroup_holds
import Theorems.hex_5d.hex_e6.Thm_Formalism_L2_SG_PoincareInHH_Cut_sratComp_holds
import Theorems.hex_70.hex_e3.Thm_Formalism_L2_SG_PoincareInHH_Cut_psiInf_mul_H
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_46.hex_01.Thm_Formalism_L2_SG_PoincareInHH_Cut_ph_eq
import Theorems.hex_c0.hex_72.Thm_Formalism_L2_SG_PoincareInHH_Cut_ph_eq_zero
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (hWD : PhWellDef X u hK) (hL : RatLevi X u) (hP : PsiProd X u) :
    PhLeftInv X u hK := by
  have hN := nfinGroup_holds (X := X) (u := u)
  have hCj := nfinConj_holds X u
  have hC := sratComp_holds X u
  have fwd : ∀ γ ∈ Srat X u, ∀ (y : X.B.I.GA) (n : X.B.I.Gf) (h : Hfin X u) (k : X.B.I.Gf),
      IsDec X u y.2 n h k → ∃ (n' : X.B.I.Gf) (h' : Hfin X u), IsDec X u (γ * y).2 n' h' k := by
    intro γ hγ y n h k hd
    obtain ⟨hγI, hγf⟩ := hC γ hγ
    obtain ⟨ν, η, hνη, -, -, hνf, hη⟩ := hL γ (Subgroup.mem_inf.1 hγ).1 hγI hγf
    set ηf : Hfin X u := iotaF X u ⟨η, hη⟩ with hηf
    have hηf' : (ηf : X.B.I.Gf) = η.2 := rfl
    refine ⟨ν.2 * ((ηf : X.B.I.Gf) * n * (ηf : X.B.I.Gf)⁻¹), ηf * h,
      (hN.1 _ hνf _ (hCj ηf n hd.1).1).1, hd.2.1, ?_⟩
    rw [hνη, Prod.snd_mul, Prod.snd_mul, hd.2.2, Subgroup.coe_mul, hηf']
    group
  intro T γ hγ y
  by_cases hex : ∃ n h k, IsDec X u y.2 n h k
  · obtain ⟨n, h, k, hd⟩ := hex
    obtain ⟨hγI, hγf⟩ := hC γ hγ
    obtain ⟨ν, η, hνη, hνF, hνI, hνf, hη⟩ := hL γ (Subgroup.mem_inf.1 hγ).1 hγI hγf
    subst hνη
    set ηG : Gam X u := ⟨η, hη⟩
    set ηf : Hfin X u := iotaF X u ηG with hηf
    set ηi : Hinf X u := iotaI X u ηG with hηi
    have hηf' : (ηf : X.B.I.Gf) = η.2 := rfl
    have hηi' : (ηi : X.B.I.Ginf) = η.1 := rfl
    have hn' : (ηf : X.B.I.Gf) * n * (ηf : X.B.I.Gf)⁻¹ ∈ X.NfinU u := (hCj ηf n hd.1).1
    have hd' : IsDec X u ((ν * η) * y).2 (ν.2 * ((ηf : X.B.I.Gf) * n * (ηf : X.B.I.Gf)⁻¹)) (ηf * h) k := by
      refine ⟨(hN.1 _ hνf _ hn').1, hd.2.1, ?_⟩
      rw [Prod.snd_mul, Prod.snd_mul, hd.2.2, Subgroup.coe_mul, hηf']
      group
    rw [ph_eq X u hK hWD T _ _ _ _ hd', ph_eq X u hK hWD T y n h k hd]
    unfold phVal
    have hψf : X.psiFinU u (ν.2 * ((ηf : X.B.I.Gf) * n * (ηf : X.B.I.Gf)⁻¹)) =
        X.psiFinU u ν.2 * X.psiFinU u n := by
      rw [(hN.1 _ hνf _ hn').2, (hCj ηf n hd.1).2]
    have hνIS : ν.1 ∈ X.SinfU u := fun v => (hνI v).1
    have hηIS : η.1 ∈ X.SinfU u := hinf_le_sinf X u η.1 ηi.2
    have hprodS : ν.1 * η.1 ∈ X.SinfU u := by
      have := hγI; rwa [Prod.fst_mul] at this
    have hW : X.Wu u ((ν * η) * y).1 = X.psiInfU u ν.1 • X.piU u η.1 (X.Wu u y.1) := by
      rw [Prod.fst_mul, Prod.fst_mul, (X.Wu_spec u).1 _ hprodS]
      change X.psiInfU u (ν.1 * η.1) • X.piU u (ν.1 * η.1) (X.Wu u y.1) = _
      rw [psiInf_mul_H X u ν.1 η.1 ηi.2, (X.piU_rep u).2.1 _ hνIS _ hηIS, (X.piU_rep u).2.2.2.1 _ hνI, one_mul]
    have hT1 : (T : X.Vpi u →ₗ[ℂ] (Hinf X u × Hfin X u → ℂ)) (X.piU u η.1 (X.Wu u y.1)) (1, ηf * h) =
        (T : X.Vpi u →ₗ[ℂ] (Hinf X u × Hfin X u → ℂ)) (X.Wu u y.1) (1, h) := by
      have h1 := T.2.2 ηi (X.Wu u y.1) (1, ηf * h)
      have h2 := (T.2.1 (X.Wu u y.1)).1 ηG (1, h)
      have e1 : ((1 : Hinf X u), ηf * h) * (ηi, 1) = (iotaI X u ηG, iotaF X u ηG) * (1, h) := by
        simp [hηi, hηf]
      rw [e1, h2] at h1
      exact h1
    rw [hW, map_smul, Pi.smul_apply, smul_eq_mul, hT1, hψf]
    have hP' := hP ν hνF hνI hνf
    linear_combination (X.psiFinU u n * X.chi2 k *
      (T : X.Vpi u →ₗ[ℂ] (Hinf X u × Hfin X u → ℂ)) (X.Wu u y.1) (1, h)) * hP'
  · have hnd : ¬ ∃ n h k, IsDec X u (γ * y).2 n h k := by
      rintro ⟨n', h', k', hd'⟩
      obtain ⟨n'', h'', hd''⟩ := fwd γ⁻¹ (inv_mem hγ) (γ * y) n' h' k' hd'
      rw [← mul_assoc, inv_mul_cancel, one_mul] at hd''
      exact hex ⟨n'', h'', k', hd''⟩
    rw [ph_eq_zero X u hK T _ hnd, ph_eq_zero X u hK T _ hex]
end Formalism.L2.SG.PoincareInHH.Cut
