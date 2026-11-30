-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CoefId.main_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:59:33.074373+00:00
-- url     : https://prove2.me/submissions/b77f5a94-0cd9-4d46-9b07-e92157b563d2

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_b4.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialCoefficientComparisonStatement
import Definitions.hex_1c.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylDenominatorProductStatement
import Definitions.hex_2e.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VandermondeSquaresStatement
import Definitions.hex_52.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdPairSumsEqSumPowersetScoreStatement
import Definitions.hex_43.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreTZeroEqLevelCountStatement
import Definitions.hex_31.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreRigidityPermEqOneStatement
import Definitions.hex_63.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarmonicWeightsCoefficient
import Theorems.hex_72.hex_e8.Thm_GlobalTheory_CompanionTheory_CoefId_coeff_eq
import Theorems.hex_13.hex_23.Thm_GlobalTheory_CompanionTheory_CoefId_den_ne_zero
import Theorems.hex_ab.hex_6f.Thm_GlobalTheory_CompanionTheory_CoefId_alt_expand
import Theorems.hex_d8.hex_2d.Thm_GlobalTheory_CompanionTheory_CoefId_step_unique
import Theorems.hex_9f.hex_88.Thm_GlobalTheory_CompanionTheory_CoefId_perm_unique
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_CompanionTheory_CoefId_harmZ_spec
import Theorems.hex_ae.hex_67.Thm_GlobalTheory_CompanionTheory_CoefId_torus_id
import Theorems.hex_fc.hex_6d.Thm_GlobalTheory_CompanionTheory_CoefId_exp_tZero
import Theorems.hex_12.hex_97.Thm_GlobalTheory_CompanionTheory_CoefId_dl_strictAnti
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_d8.hex_be.Thm_Formalism_FrobeniusOrbits_Inertia_sign_one
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefId
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.CoefId
theorem _root_.solution {n : ℕ} (lam : Fin n → ℤ) (hl : Antitone lam) (F : Finset (Fin n → ℤ)) (hF : ∀ ν ∈ F, Antitone ν)
    (c : (Fin n → ℤ) → ℂ)
    (hc : ∀ z : Fin n → ℂ, (∀ a, ‖z a‖ = 1) → Function.Injective (fun a => z a ^ 2) →
      ∑ ν ∈ F, c ν * weylChar ν z = (∏ a, ∏ b, (1 + z a / z b)) * weylChar lam (fun a => z a ^ 2))
    (μ : Fin n → ℤ) (hμ : μ ∈ harmZ lam) : μ ∈ F ∧ c μ = 2 ^ n := by
  classical
  obtain ⟨lv, hlv, rfl⟩ := Finset.mem_image.1 hμ
  set lev : Fin n → ℕ := fun a => (lv a : ℕ) with hlevdef
  have hlev : IsLev lam lev := (Finset.mem_filter.1 hlv).2
  have hm : Monotone lev := hlev.1
  set μ := muZ lam lev with hμdef
  have hμa : Antitone μ := harmZ_spec lam hl lev hlev
  have key := coeff_eq (F ×ˢ (univ : Finset (Equiv.Perm (Fin n))))
    ((univ : Finset (Equiv.Perm (Fin n))) ×ˢ (prs n).powerset)
    (fun x => c x.1 * ((Equiv.Perm.sign x.2 : ℤ) : ℂ)) (fun x => 2 ^ n * ((Equiv.Perm.sign x.1 : ℤ) : ℂ))
    (fun x a => x.1 (x.2 a) + dl n (x.2 a))
    (fun x a => 2 * (lam (x.1 a) + dl n (x.1 a)) + score x.2 a - ((n : ℤ) - 1))
    (by
      intro z hz hinj
      have h0 : ∀ a, z a ≠ 0 := fun a h => by simpa [h] using hz a
      have hzi : Function.Injective z := fun a b h => hinj (by simp only [h])
      have hA := den_ne_zero z hzi
      have ht := torus_id lam z h0 hinj
      have hnum : ∀ ν : Fin n → ℤ, weylChar ν z * (Matrix.of fun i j : Fin n => z i ^ (n - 1 - (j : ℕ))).det =
          ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * mon (fun a => ν (σ a) + dl n (σ a)) z := by
        intro ν
        rw [weylChar, div_mul_cancel₀ _ hA]
        exact alt_expand (fun j => ν j + dl n j) z
      rw [← hc z hz hinj] at ht
      rw [Finset.sum_product, Finset.sum_product]
      have e1 : ∑ x ∈ F, ∑ y : Equiv.Perm (Fin n), c x * ((Equiv.Perm.sign y : ℤ) : ℂ) *
          mon (fun a => x (y a) + dl n (y a)) z =
          (∑ ν ∈ F, c ν * weylChar ν z) * (Matrix.of fun i j : Fin n => z i ^ (n - 1 - (j : ℕ))).det := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [mul_assoc, hnum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ => by ring
      refine e1.trans (ht.trans ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun T _ => by ring)
    (fun a => μ a + dl n a)
  have hLs : StrictAnti (fun a => lam a + dl n a) := fun a b h =>
    add_lt_add_of_le_of_lt (hl h.le) (dl_strictAnti h)
  have hRf : ((univ : Finset (Equiv.Perm (Fin n))) ×ˢ (prs n).powerset).filter
      (fun x => (fun a => 2 * (lam (x.1 a) + dl n (x.1 a)) + score x.2 a - ((n : ℤ) - 1)) = fun a => μ a + dl n a) =
      {(1, tZero lev)} := by
    ext ⟨σ, T⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_powerset,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hT, he⟩
      refine step_unique lev hm (fun a => lam a + dl n a) hLs (fun a b hab => ?_) σ T hT fun a => ?_
      · have h1 := a.2
        have h2 := b.2
        simp only [hlev.2 a b hab, dl]
        omega
      · have h1 := congrFun he a
        have h2 := exp_tZero lam lev hm a
        linarith
    · rintro ⟨rfl, rfl⟩
      exact ⟨Finset.filter_subset _ _, funext fun a => by simpa using exp_tZero lam lev hm a⟩
  have hLf : (F ×ˢ (univ : Finset (Equiv.Perm (Fin n)))).filter
      (fun x => (fun a => x.1 (x.2 a) + dl n (x.2 a)) = fun a => μ a + dl n a) =
      if μ ∈ F then {(μ, 1)} else ∅ := by
    ext ⟨ν, σ⟩
    have hu : (ν, σ) ∈ (F ×ˢ (univ : Finset (Equiv.Perm (Fin n)))).filter
        (fun x => (fun a => x.1 (x.2 a) + dl n (x.2 a)) = fun a => μ a + dl n a) ↔ μ ∈ F ∧ ν = μ ∧ σ = 1 := by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hν, he⟩
        have hs : σ = 1 := perm_unique (fun a => ν a + dl n a) (fun a => μ a + dl n a)
          (fun a b h => add_lt_add_of_le_of_lt (hF ν hν h.le) (dl_strictAnti h))
          (fun a b h => add_lt_add_of_le_of_lt (hμa h.le) (dl_strictAnti h)) σ (fun a => congrFun he a)
        subst hs
        have hν' : ν = μ := funext fun a => by simpa using congrFun he a
        subst hν'
        exact ⟨hν, rfl, rfl⟩
      · rintro ⟨hμF, rfl, rfl⟩
        exact ⟨hμF, rfl⟩
    rw [hu]
    split_ifs with h <;> simp [h]
  rw [hLf, hRf] at key
  by_cases hmem : μ ∈ F
  · rw [if_pos hmem, Finset.sum_singleton, Finset.sum_singleton] at key
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, mul_one] at key
    exact ⟨hmem, key⟩
  · rw [if_neg hmem, Finset.sum_empty, Finset.sum_singleton] at key
    exact absurd key.symm (by simpa using pow_ne_zero n (two_ne_zero (α := ℂ)))
end GlobalTheory.CompanionTheory.CoefId
