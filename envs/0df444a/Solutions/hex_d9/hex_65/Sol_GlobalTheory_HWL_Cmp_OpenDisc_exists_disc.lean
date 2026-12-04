-- Prove2me | solution 1 for GlobalTheory.HWL.Cmp.OpenDisc.exists_disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:03:26.515601+00:00
-- url     : https://prove2.me/submissions/8f0b79fa-3106-4b9c-b27a-788b55df6e76

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_05.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SandZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
import Definitions.hex_0c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeffSubstLe
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocAinfUntiltEpsOneEqZeta
import Definitions.hex_e7.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenDiscConvergentRingWithExpansions
import Theorems.hex_b2.hex_bc.Thm_GlobalTheory_HWL_Cmp_OpenDisc_prim_pow
import Theorems.hex_a3.hex_78.Thm_GlobalTheory_HWL_Cmp_OpenDisc_isExp_one_dvd
import Theorems.hex_28.hex_e1.Thm_GlobalTheory_HWL_Cmp_OpenDisc_exAlg_spec
import Theorems.hex_39.hex_9d.Thm_P2M_GlobalTheory_HWL_Cmp_OpenDisc_exAlg_spec__a618e6d8011d
import Theorems.hex_b4.hex_0b.Thm_P2M_GlobalTheory_HWL_Cmp_OpenDisc_subst___0ca4b0af7f8b
import Theorems.hex_d3.hex_96.Thm_P2M_GlobalTheory_HWL_Cmp_OpenDisc_subst___3dbab817095d
import Theorems.hex_c6.hex_08.Thm_P2M_GlobalTheory_HWL_Cmp_OpenDisc___mem_0e946f350aa0
import Theorems.hex_1c.hex_3e.Thm_P2M_GlobalTheory_HWL_Cmp_OpenDisc___mem_c096b9fc0d83
import Theorems.hex_62.hex_87.Thm_P2M_GlobalTheory_HWL_Cmp_OpenDisc__Q_pow_820655ffec0b
import Theorems.hex_03.hex_24.Thm_GlobalTheory_HWL_Cmp_OpenDisc_unit_pi
import Theorems.hex_1e.hex_62.Thm_GlobalTheory_HWL_Cmp_OpenDisc_l_pow_inv_ne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d9.hex_aa.Thm_GlobalTheory_HWL_Disc_Ev_add
import Theorems.hex_3f.hex_31.Thm_GlobalTheory_HWL_Disc_Ev_mul
import Theorems.hex_2d.hex_b2.Thm_GlobalTheory_HWL_Disc_Ev_smul
import Theorems.hex_b8.hex_6d.Thm_GlobalTheory_HWL_Disc_SC_add
import Theorems.hex_60.hex_1a.Thm_GlobalTheory_HWL_Disc_SC_mul
import Theorems.hex_17.hex_67.Thm_GlobalTheory_HWL_conv_expansion
import Theorems.hex_3c.hex_42.Thm_P2M_GlobalTheory_HWL_Cmp__L_apply_ec258d696dde
import Theorems.hex_53.hex_80.Thm_P2M_GlobalTheory_HWL_Cmp__L_apply_f84d1be9e8fb
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Cmp GlobalTheory.HWL.Cmp.OpenDisc
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.HWL.Cmp
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}
variable {n : ℕ}
variable {P : LocPrime l} {K : FinExt l} {s : ℕ} {Γ : GamS P K s LL}
set_option maxHeartbeats 1600000
namespace GlobalTheory.HWL.Cmp.OpenDisc
theorem _root_.solution (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI)
    (K : FinExt l) (s : ℕ) (LL : FinExt l) (_ : Good K s LL) (Γ : GamS P K s LL) (R : WSer Γ) (I : IoS AI R)
    (_ : IoW I) (β : RA LL →+* ↥LL.1 ⊗[ℚ_[l]] P.R.B) (hβ : IsBeta AI β)
    (J : LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K)) → ↥LL.1 ⊗[ℚ_[l]] P.R.B) (hJ : IsEval I β J)
    (h : ∀ (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) (ζ : ↥LL.1), (∃ j : ℕ, IsPrimitiveRoot ζ (l ^ j)) →
      ∀ a : LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)), IsExp ζ (toLL a i) (R.lev i ζ a))
    (hlet : ∀ (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) (c : ↥(K0 K)),
      ((1 : ↥LL.1) ⊗ₜ[ℚ_[l]] algebraMap ↥(K0 K) P.R.B c) * β (I.io (letE i)) = Γ.emb i c • β (I.io (letE i))) :
    ∃ D : Disc R (β.comp I.io.toRingHom) ((((l : ℚ_[l]) ^ s)⁻¹) • P.ιB P.tB)
        (algebraMap (Om l) P.R.BdR (P.ζQ s)),
      (∀ a : LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K)), (∀ i, Conv (a i)) → a ∈ D.C) ∧
        (D.t : LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K))) = fun _ => logS LL := by
  have hc := conv_expansion l LL 1 (norm_sub_one_lt prim_one)
  have hone : J 1 = 1 := by
    have h1 := hJ.ext 1
    rw [map_one, map_one] at h1
    rw [← h1]
    congr 1
    funext i
    simp [toLL]
  have hιs : ∀ b, (P.PD K).ι ((((l : ℚ_[l]) ^ s)⁻¹) • b) = (((l : ℚ_[l]) ^ s)⁻¹) • P.ιB b := fun b => by
    rw [P.PD_ι, map_smul]
  refine ⟨{
    C := convAlg LL _
    toL_mem := fun a i => hc.2.2.1 (a i)
    cst_mem := fun c i => conv_C (c i)
    γ_mem := γ_mem h
    φ_mem := φ_mem h
    t := ⟨fun _ => logS LL, fun _ => hc.2.2.2.1⟩
    t_zero := fun _ => by simp [logS]
    J := evalAlg J hJ.add hJ.mul hJ.smul hone
    J_toL := fun a => hJ.ext a
    J_φ := fun a => ?_
    J_γ := fun g a => ?_
    tb := (((l : ℚ_[l]) ^ s)⁻¹) • P.tB
    tb_unit := ?_
    periodDiscJ_tateElement := hJ.log
    ι_tb := hιs _
    tS_mem := ?_
    π_unit := unit_pi T I β hβ
    letter := hlet
    ex := exAlg
    ex_toL := fun i ζ a => ?_
    ex_cst := fun i ζ c => isExp_unique (exAlg_spec i ζ _) (isExp_C (norm_sub_one_lt (prim_pt ζ)) (c i))
    numEx_t_eq_fifteen := fun i ζ => isExp_unique (exAlg_spec i ζ _)
      ((conv_expansion l LL _ (norm_sub_one_lt (prim_pt ζ))).2.2.2.2
        ((prim_pt ζ).imp fun _ hj => hj.pow_eq_one))
    ex_γ := fun g i ζ ζ' j a hζ hv hζ' f => ?_
    ex_φ := fun i ζ hζ f => ?_
    ex_one := fun i f w hw => isExp_one_dvd (f.2 i) (exAlg_spec' i prim_one f) hw
    taylor := fun i ζ ι hι hζ f m => ?_ }, fun a ha => ha, rfl⟩
  · have h1 : (P.PD K).φ = P.φB := AlgHom.ext (P.PD_φ K)
    rw [h1]
    change J (φL ↥LL.1 _ (P.PD K).p a.1) = _
    rw [φL_apply, P.PD_p]
    exact hJ.frob a.1 a.2
  · have h1 : ((P.PD K).actB g).toAlgHom.restrictScalars ℚ_[l] = (P.actQ (g : GQ l)).toAlgHom :=
      AlgHom.ext (P.PD_actB K g)
    rw [h1]
    change J (γL R _ a.1) = _
    rw [γL_apply]
    exact hJ.gal g a.1 a.2
  · rw [Algebra.smul_def]
    exact ((l_pow_inv_ne s).isUnit.map _).mul (P.period_datum_t_eq K ▸ (P.PD K).t_unit)
  · have h1 := (P.PD K).mem_filtration_one
    rw [P.PD_ι, P.period_datum_t_eq] at h1
    exact Submodule.smul_of_tower_mem _ _ h1
  · by_cases hζ : ∃ j : ℕ, IsPrimitiveRoot ζ (l ^ j)
    · exact isExp_unique (exAlg_spec' i hζ _) (h i ζ hζ a)
    · have h1 := exAlg_spec i ζ (⟨toL _ _ _ a, fun i => hc.2.2.1 (a i)⟩ : ↥(convAlg LL _))
      rw [pt_of_not hζ] at h1
      rw [R.lev_junk i ζ (by rwa [P.PD_p])]
      exact isExp_unique h1 (h i 1 prim_one a)
  · have hζ1 : ∃ j : ℕ, IsPrimitiveRoot ζ (l ^ j) := ⟨j, by rwa [P.PD_p] at hζ⟩
    subst hζ'
    exact isExp_unique (exAlg_spec' i hζ1 _)
      (subst_γ h g i ζ j a hζ hv f.1 _ (f.2 i) (exAlg_spec' i (prim_pow hζ1 a) f)).2
  · have hζ1 : ∃ j : ℕ, IsPrimitiveRoot ζ (l ^ j) := by rwa [P.PD_p] at hζ
    exact isExp_unique (exAlg_spec' i hζ1 _)
      (subst_φ h i ζ hζ f.1 _ (f.2 _) (exAlg_spec' (i - 1) (prim_pow hζ1 _) f)).2
  · rcases subsingleton_or_nontrivial P.R.BdR with hs | hs
    · rw [Subsingleton.elim (_ - _ : P.R.BdR) 0]
      exact Submodule.zero_mem _
    have hζ1 : ζ ^ l ^ s = 1 := by
      apply ι.toRingHom.injective
      change ι _ = ι _
      rw [map_pow, hζ, ← map_pow, ζQ_pow, map_one, map_one]
    have h1 : (P.PD K).ι.restrictScalars ℚ_[l] = P.ιB := AlgHom.ext (P.PD_ι K)
    rw [h1]
    exact hJ.taylor i ζ ι hι hζ f.1 f.2 _ (exAlg_spec' i (prim_of_pow hζ1) f) m
end GlobalTheory.HWL.Cmp.OpenDisc
