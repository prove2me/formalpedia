-- Prove2me | solution 1 for GlobalTheory.LevSplit.latHat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:21:26.839321+00:00
-- url     : https://prove2.me/submissions/6dc7e15f-7307-4bcc-8545-0fc6d1e0c48f

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Theorems.hex_53.hex_71.Thm_GlobalTheory_LevSplit_swp_bij
import Theorems.hex_a6.hex_48.Thm_GlobalTheory_LevSplit_one_tmul_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevSplit
open Formalism.IndefR.Lev Formalism.L2.DIV
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.LevSplit
theorem _root_.solution (Λ : Submodule (𝓞 E) (Fin n → E))
    (y : Fin n → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F ⊗[F] E) :
    y ∈ Formalism.MainNotions.StandardLattice.latHat F E (Λ : Set (Fin n → E)) ↔
      (fun i => swp F E (y i)) ∈ Formalism.L2.Herm.hatL (F := F) Λ := by
  set H := Formalism.MainNotions.StandardLattice.latHat F E (Λ : Set (Fin n → E)) with hH
  constructor
  · intro hy
    refine AddSubgroup.closure_induction
      (p := fun y _ => (fun i => swp F E (y i)) ∈ Formalism.L2.Herm.hatL (F := F) Λ) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨a, ha, x, hx, rfl⟩
      have h1 : (fun i => Formalism.UG.inclE (F := F) (Formalism.L2.Herm.Af F) (x i)) ∈
          Formalism.L2.Herm.hatL (F := F) Λ := Submodule.subset_span ⟨x, hx, rfl⟩
      have h2 := Submodule.smul_mem _ (⟨_, one_tmul_mem ha⟩ : Formalism.L2.Herm.intAf F E) h1
      convert h2 using 1
      funext i
      show x i ⊗ₜ[F] a = ((1 : E) ⊗ₜ[F] a) * (x i ⊗ₜ[F] 1)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    · simp only [Pi.zero_apply, map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      simp only [Pi.add_apply, map_add]; exact Submodule.add_mem _ ha hb
    · intro a _ ha
      simp only [Pi.neg_apply, map_neg]; exact Submodule.neg_mem _ ha
  · have gen : ∀ (b : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F) (_ : b ∈ Formalism.MainNotions.StandardLattice.intAf F) (c : 𝓞 E), ∀ y ∈ H,
        (b ⊗ₜ[F] (c : E)) • y ∈ H := by
      intro b hb c y hy
      refine AddSubgroup.closure_induction (p := fun y _ => (b ⊗ₜ[F] (c : E)) • y ∈ H) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨a, ha, x, hx, rfl⟩
        refine AddSubgroup.subset_closure ⟨b * a, fun w => ?_, c • x, Λ.smul_mem c hx, ?_⟩
        · rw [map_mul]; exact mul_mem (hb w) (ha w)
        · funext i
          show (b ⊗ₜ[F] (c : E)) * (a ⊗ₜ[F] x i) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul]; rfl
      · rw [smul_zero]; exact zero_mem _
      · intro a a' _ _ ha ha'
        rw [smul_add]; exact add_mem ha ha'
      · intro a _ ha
        rw [smul_neg]; exact neg_mem ha
    have one_int : (1 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F) ∈ Formalism.MainNotions.StandardLattice.intAf F := fun v => by
      rw [map_one]; exact one_mem _
    have stab : ∀ s ∈ Formalism.L2.Herm.intAf F E, ∀ t, swp F E t = s → ∀ y ∈ H, t • y ∈ H := by
      intro s hs
      refine Subring.closure_induction (p := fun s _ => ∀ t, swp F E t = s → ∀ y ∈ H, t • y ∈ H)
        ?_ ?_ ?_ ?_ ?_ ?_ hs
      · rintro _ (⟨⟨_, c, rfl⟩, rfl⟩ | ⟨b, rfl⟩) t ht
        · have : t = (1 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F) ⊗ₜ[F] (c : E) := swp_bij.1 ht
          rw [this]; exact gen 1 one_int c
        · have : t = (b : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F) ⊗ₜ[F] ((1 : 𝓞 E) : E) :=
            swp_bij.1 ht
          rw [this]; exact gen b b.2 1
      · intro t ht y _
        have : t = 0 := swp_bij.1 (by rw [ht, map_zero])
        rw [this, zero_smul]; exact zero_mem _
      · intro t ht y hy
        have : t = 1 := swp_bij.1 (by rw [ht, map_one])
        rw [this, one_smul]; exact hy
      · intro a b _ _ ha hb t ht y hy
        obtain ⟨a', rfl⟩ := swp_bij.2 a
        obtain ⟨b', rfl⟩ := swp_bij.2 b
        have : t = a' + b' := swp_bij.1 (by rw [ht, map_add])
        rw [this, add_smul]; exact add_mem (ha _ rfl y hy) (hb _ rfl y hy)
      · intro a _ ha t ht y hy
        obtain ⟨a', rfl⟩ := swp_bij.2 a
        have : t = -a' := swp_bij.1 (by rw [ht, map_neg])
        rw [this, neg_smul]; exact neg_mem (ha _ rfl y hy)
      · intro a b _ _ ha hb t ht y hy
        obtain ⟨a', rfl⟩ := swp_bij.2 a
        obtain ⟨b', rfl⟩ := swp_bij.2 b
        have : t = a' * b' := swp_bij.1 (by rw [ht, map_mul])
        rw [this, mul_smul]; exact ha _ rfl _ (hb _ rfl y hy)
    have main : ∀ z ∈ Formalism.L2.Herm.hatL (F := F) Λ, ∀ y, (fun i => swp F E (y i)) = z → y ∈ H := by
      intro z hz
      refine Submodule.span_induction (p := fun z _ => ∀ y, (fun i => swp F E (y i)) = z → y ∈ H) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨x, hx, rfl⟩ y hy
        refine AddSubgroup.subset_closure ⟨1, one_int, x, hx, ?_⟩
        funext i
        exact swp_bij.1 (congrFun hy i)
      · intro y hy
        have : y = 0 := funext fun i => swp_bij.1 (by rw [congrFun hy i]; simp)
        rw [this]; exact zero_mem _
      · intro a b _ _ ha hb y hy
        choose a' ha' using fun i => swp_bij.2 (a i)
        choose b' hb' using fun i => swp_bij.2 (b i)
        have : y = a' + b' := funext fun i => swp_bij.1 (by
          rw [congrFun hy i, Pi.add_apply, Pi.add_apply, map_add, ha', hb'])
        rw [this]; exact add_mem (ha _ (funext ha')) (hb _ (funext hb'))
      · intro c a _ ha y hy
        choose a' ha' using fun i => swp_bij.2 (a i)
        obtain ⟨t, ht⟩ := swp_bij.2 (c : E ⊗[F] Formalism.L2.Herm.Af F)
        have : y = t • a' := funext fun i => swp_bij.1 (by
          rw [congrFun hy i, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, map_mul, ha', ht]; rfl)
        rw [this]; exact stab _ c.2 t ht _ (ha _ (funext ha'))
    exact fun h => main _ h y rfl
end GlobalTheory.LevSplit
