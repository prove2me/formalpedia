-- Prove2me | solution 1 for GlobalTheory.TameIwahori.PermCell.exists_isIwVec_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:28:12.961148+00:00
-- url     : https://prove2.me/submissions/dd2908e2-79aa-4148-ba7e-082eeaf4f32a

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_25.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyInv
import Definitions.hex_03.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameIwahoriVectorTwoBlockProductPermValueFirst
import Theorems.hex_b9.hex_d8.Thm_GlobalTheory_TameIwahori_PermCell_permGL_mem_KO
import Theorems.hex_68.hex_ea.Thm_GlobalTheory_TameIwahori_PermCell_val_det_of_mem_KO
import Theorems.hex_e8.hex_70.Thm_P2M_GlobalTheory_TameIwahori_PermCell_emb__one_apply_7e6b7c37a189
import Theorems.hex_6b.hex_4b.Thm_P2M_GlobalTheory_TameIwahori_PermCell_emb__one_mem_KO_7986e8e71a08
import Theorems.hex_fb.hex_31.Thm_GlobalTheory_TameIwahori_PermCell_conj_apply
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_df.hex_09.Thm_GlobalTheory_SmGL_Stages_coord_rTensor
import Theorems.hex_5d.hex_b9.Thm_GlobalTheory_SmGL_Stages_dat_apply
import Theorems.hex_07.hex_77.Thm_GlobalTheory_SmGL_Stages_dl_apply
import Theorems.hex_05.hex_f0.Thm_GlobalTheory_SmGL_Stages_pr_sec
import Theorems.hex_13.hex_fe.Thm_GlobalTheory_SmGL_isUnram_absPow
import Theorems.hex_c1.hex_ac.Thm_GlobalTheory_SmGL_iwahori_le_KO
import Theorems.hex_9c.hex_67.Thm_GlobalTheory_SmGL_val_diagT
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
import Theorems.hex_7a.hex_89.Thm_P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
import Theorems.hex_ee.hex_6b.Thm_P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
import Theorems.hex_21.hex_6f.Thm_P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.TameIwahori GlobalTheory.TameIwahori.PermCell
namespace GlobalTheory.TameIwahori.PermCell
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (r t : ℕ) (θ : Fin (r + t) → kˣ →* ℂˣ) (V : Type) [AddCommGroup V]
    [Module ℂ V] (W : Type) [AddCommGroup W] [Module ℂ W] (σ₁ : Representation ℂ (GL (Fin r) k) V)
    (σ₂ : Representation ℂ (GL (Fin t) k) W) (f : _) (w : Equiv.Perm (Fin (r + t))),
    IsIwVec θ (prod₂ σ₁ σ₂) f → f.1.1 (GlobalTheory.Parabolic.permGL k w) ≠ 0 →
    ∃ (s : Equiv.Perm (Fin r)) (y : V), y ≠ 0 ∧
      IsIwVec (fun i => θ (w.symm (Fin.castAdd t (s i)))) σ₁ y := by
  intro k _ _ _ _ r t θ V _ _ W _ _ σ₁ σ₂ f w hf hx
  classical
  have he : ∀ i : Fin r, stdSum (rfl : r + t = r + t) (Sum.inl i) = Fin.castAdd t i :=
    fun i => Fin.ext (by simp)
  have hPK := permGL_mem_KO (k := k) w

  have law : ∀ (q : parab k (two (stdSum (rfl : r + t = r + t)))) (g : GL (Fin (r + t)) k),
      f.1.1 ((q : GL (Fin (r + t)) k) * g) =
        Stages.dat (stdSum (rfl : r + t = r + t)) (extTensor σ₁ σ₂) q (f.1.1 g) := fun q g => f.1.2 q g
  have step : ∀ m : GL (Fin r) k, m ∈ KO k (Fin r) →
      f.1.1 (emb₂ k (stdSum (rfl : r + t = r + t)) (m, 1) * GlobalTheory.Parabolic.permGL k w) =
        LinearMap.rTensor W (σ₁ m) (f.1.1 (GlobalTheory.Parabolic.permGL k w)) := by
    intro m hm
    have h := law (Stages.sec (stdSum (rfl : r + t = r + t)) (m, 1)) (GlobalTheory.Parabolic.permGL k w)
    rw [Stages.dat_apply, Stages.dl_apply, Stages.pr_sec] at h
    have hv := val_det_of_mem_KO hm
    simp only [isUnram_absPow k _ _ hv, map_one, one_mul, Units.val_one, one_smul] at h
    refine h.trans ?_
    show TensorProduct.map (σ₁ m) (σ₂ 1) _ = _
    rw [map_one]
    rfl

  set s := Tuple.sort (fun i => w.symm (Fin.castAdd t i)) with hs
  have hmono : StrictMono (fun i => w.symm (Fin.castAdd t (s i))) :=
    (Tuple.monotone_sort (fun i => w.symm (Fin.castAdd t i))).strictMono_of_injective
      ((w.symm.injective.comp (Fin.castAdd_injective r t)).comp s.injective)
  have hSK := permGL_mem_KO (k := k) s
  have hSapp : ∀ (g : GL (Fin r) k) (i j : Fin r),
      ((GlobalTheory.Parabolic.permGL k s * g * (GlobalTheory.Parabolic.permGL k s)⁻¹ : GL (Fin r) k) :
        Matrix (Fin r) (Fin r) k) (s i) (s j) = (g : Matrix (Fin r) (Fin r) k) i j :=
    fun g i j => GlobalTheory.Parabolic.conj_permGL_apply s g i j
  have hent : ∀ (m : GL (Fin r) k) (a b : Fin r ⊕ Fin t),
      (((GlobalTheory.Parabolic.permGL k w)⁻¹ * emb₂ k (stdSum (rfl : r + t = r + t)) (m, 1) *
          GlobalTheory.Parabolic.permGL k w : GL (Fin (r + t)) k) : Matrix (Fin (r + t)) (Fin (r + t)) k)
        (w.symm (stdSum rfl a)) (w.symm (stdSum rfl b)) =
        fromBlocks (m : Matrix (Fin r) (Fin r) k) 0 0 1 a b := by
    intro m a b
    rw [conj_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, emb₂_one_apply]
  have hsurj : ∀ p : Fin (r + t), ∃ a, w.symm (stdSum (rfl : r + t = r + t) a) = p :=
    fun p => ⟨(stdSum (rfl : r + t = r + t)).symm (w p), by simp⟩
  have hmove : ∀ m : GL (Fin r) k,
      emb₂ k (stdSum (rfl : r + t = r + t)) (m, 1) * GlobalTheory.Parabolic.permGL k w =
        GlobalTheory.Parabolic.permGL k w * ((GlobalTheory.Parabolic.permGL k w)⁻¹ *
          emb₂ k (stdSum (rfl : r + t = r + t)) (m, 1) * GlobalTheory.Parabolic.permGL k w) := by
    intro m; group

  have fix : ∀ g ∈ KO k (Fin r), (∀ i j, j < i → valuation k ((g : Matrix (Fin r) (Fin r) k) i j) < 1) →
      (∀ i, valuation k ((g : Matrix (Fin r) (Fin r) k) i i - 1) < 1) →
      LinearMap.rTensor W (σ₁ (GlobalTheory.Parabolic.permGL k s * g * (GlobalTheory.Parabolic.permGL k s)⁻¹))
        (f.1.1 (GlobalTheory.Parabolic.permGL k w)) = f.1.1 (GlobalTheory.Parabolic.permGL k w) := by
    intro g hg hlow hdiag
    have hm : GlobalTheory.Parabolic.permGL k s * g * (GlobalTheory.Parabolic.permGL k s)⁻¹ ∈ KO k (Fin r) :=
      mul_mem (mul_mem hSK hg) (inv_mem hSK)
    have hK := mul_mem (mul_mem (inv_mem hPK) (emb₂_one_mem_KO (t := t) hm)) hPK
    have h1 := hf.1 _ hK ?_ ?_
    · rw [← step _ hm, hmove]
      exact congrArg (fun F => F.1.1 (GlobalTheory.Parabolic.permGL k w)) h1
    · intro p q hpq
      obtain ⟨a, rfl⟩ := hsurj p
      obtain ⟨b, rfl⟩ := hsurj q
      rw [hent]
      rcases a with a | a <;> rcases b with b | b
      · obtain ⟨i, rfl⟩ := s.surjective a
        obtain ⟨j, rfl⟩ := s.surjective b
        rw [fromBlocks_apply₁₁, hSapp]
        rw [he, he] at hpq
        exact hlow i j (hmono.lt_iff_lt.1 hpq)
      · simp
      · simp
      · have hab : a ≠ b := by
          rintro rfl; exact lt_irrefl _ hpq
        rw [fromBlocks_apply₂₂, one_apply_ne hab]
        simp
    · intro p
      obtain ⟨a, rfl⟩ := hsurj p
      rw [hent]
      rcases a with a | a
      · obtain ⟨i, rfl⟩ := s.surjective a
        rw [fromBlocks_apply₁₁, hSapp]
        exact hdiag i
      · simp

  have tor : ∀ τ ∈ torusO k (Fin r),
      LinearMap.rTensor W (σ₁ (GlobalTheory.Parabolic.permGL k s * diagT k (Fin r) τ * (GlobalTheory.Parabolic.permGL k s)⁻¹))
        (f.1.1 (GlobalTheory.Parabolic.permGL k w)) =
        (torusChar (fun i => θ (w.symm (Fin.castAdd t (s i)))) τ : ℂ) • f.1.1 (GlobalTheory.Parabolic.permGL k w) := by
    intro τ hτ
    have hm : GlobalTheory.Parabolic.permGL k s * diagT k (Fin r) τ * (GlobalTheory.Parabolic.permGL k s)⁻¹ ∈ KO k (Fin r) :=
      mul_mem (mul_mem hSK (iwahori_le_KO k (Fin r) (diagT_mem_iwahori hτ))) (inv_mem hSK)
    let τ' : Fin (r + t) → kˣ := fun p =>
      Sum.elim (fun a => τ (s.symm a)) (fun _ => 1) ((stdSum (rfl : r + t = r + t)).symm (w p))
    have hτ'e : ∀ a, τ' (w.symm (stdSum (rfl : r + t = r + t) a)) = Sum.elim (fun a => τ (s.symm a)) (fun _ => 1) a :=
      fun a => by simp [τ']
    have hτ' : τ' ∈ torusO k (Fin (r + t)) := by
      intro p
      obtain ⟨a, rfl⟩ := hsurj p
      rw [hτ'e]
      rcases a with a | a
      · exact hτ _
      · simp
    have hh : (GlobalTheory.Parabolic.permGL k w)⁻¹ * emb₂ k (stdSum (rfl : r + t = r + t))
        (GlobalTheory.Parabolic.permGL k s * diagT k (Fin r) τ * (GlobalTheory.Parabolic.permGL k s)⁻¹, 1) *
          GlobalTheory.Parabolic.permGL k w = diagT k (Fin (r + t)) τ' := by
      ext p q
      obtain ⟨a, rfl⟩ := hsurj p
      obtain ⟨b, rfl⟩ := hsurj q
      rw [hent, val_diagT, diagonal_apply, hτ'e]
      rcases a with a | a <;> rcases b with b | b
      · obtain ⟨i, rfl⟩ := s.surjective a
        obtain ⟨j, rfl⟩ := s.surjective b
        rw [fromBlocks_apply₁₁, hSapp, val_diagT, diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg hij, if_neg]
          intro h
          exact hij (s.injective (Sum.inl_injective ((stdSum (rfl : r + t = r + t)).injective
            (w.symm.injective h))))
      · simp
      · simp
      · rw [fromBlocks_apply₂₂, one_apply]
        by_cases hab : a = b
        · subst hab; simp
        · rw [if_neg hab, if_neg]
          intro h
          exact hab (Sum.inr_injective ((stdSum (rfl : r + t = r + t)).injective (w.symm.injective h)))
    have hc : torusChar θ τ' = torusChar (fun i => θ (w.symm (Fin.castAdd t (s i)))) τ := by
      rw [torusChar_apply, torusChar_apply]
      calc ∏ p, θ p (τ' p)
          = ∏ a : Fin r ⊕ Fin t, θ (w.symm (stdSum (rfl : r + t = r + t) a))
              (τ' (w.symm (stdSum (rfl : r + t = r + t) a))) :=
            (Equiv.prod_comp ((stdSum (rfl : r + t = r + t)).trans w.symm) (fun p => θ p (τ' p))).symm
        _ = ∏ a : Fin r, θ (w.symm (stdSum (rfl : r + t = r + t) (Sum.inl a))) (τ (s.symm a)) := by
            rw [Fintype.prod_sum_type]
            simp only [hτ'e, Sum.elim_inl, Sum.elim_inr, map_one, Finset.prod_const_one, mul_one]
        _ = ∏ i, θ (w.symm (Fin.castAdd t (s i))) (τ i) := by
            refine (Equiv.prod_comp s (fun a => θ (w.symm (stdSum (rfl : r + t = r + t) (Sum.inl a)))
              (τ (s.symm a)))).symm.trans ?_
            simp only [he, Equiv.symm_apply_apply]
    have h1 := hf.2 τ' hτ'
    rw [← hh] at h1
    rw [← step _ hm, hmove, ← hc]
    exact congrArg (fun F => F.1.1 (GlobalTheory.Parabolic.permGL k w)) h1

  let b := Module.Basis.ofVectorSpace ℂ W
  obtain ⟨i₀, hi₀⟩ : ∃ i, TensorProduct.equivFinsuppOfBasisRight b (f.1.1 (GlobalTheory.Parabolic.permGL k w)) i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx ((TensorProduct.equivFinsuppOfBasisRight b).map_eq_zero_iff.1 (Finsupp.ext h))
  set y₀ := TensorProduct.equivFinsuppOfBasisRight b (f.1.1 (GlobalTheory.Parabolic.permGL k w)) i₀ with hy₀
  have fix0 : ∀ g ∈ KO k (Fin r), (∀ i j, j < i → valuation k ((g : Matrix (Fin r) (Fin r) k) i j) < 1) →
      (∀ i, valuation k ((g : Matrix (Fin r) (Fin r) k) i i - 1) < 1) →
      σ₁ (GlobalTheory.Parabolic.permGL k s * g * (GlobalTheory.Parabolic.permGL k s)⁻¹) y₀ = y₀ := by
    intro g hg hlow hdiag
    rw [hy₀, ← Stages.coord_rTensor, fix g hg hlow hdiag]
  have tor0 : ∀ τ ∈ torusO k (Fin r),
      σ₁ (GlobalTheory.Parabolic.permGL k s * diagT k (Fin r) τ * (GlobalTheory.Parabolic.permGL k s)⁻¹) y₀ =
        (torusChar (fun i => θ (w.symm (Fin.castAdd t (s i)))) τ : ℂ) • y₀ := by
    intro τ hτ
    rw [hy₀, ← Stages.coord_rTensor, tor τ hτ, map_smul, Finsupp.smul_apply]
  have hback : ∀ (g : GL (Fin r) k) (v : V), σ₁ g (σ₁ (GlobalTheory.Parabolic.permGL k s)⁻¹ v) =
      σ₁ (GlobalTheory.Parabolic.permGL k s)⁻¹
        (σ₁ (GlobalTheory.Parabolic.permGL k s * g * (GlobalTheory.Parabolic.permGL k s)⁻¹) v) := by
    intro g v
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
    congr 2
    group
  refine ⟨s, σ₁ (GlobalTheory.Parabolic.permGL k s)⁻¹ y₀, ?_, ?_, ?_⟩
  · intro h0
    apply hi₀
    have := congrArg (σ₁ (GlobalTheory.Parabolic.permGL k s)) h0
    rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, map_zero,
      Module.End.one_apply] at this
  · intro g hg hlow hdiag
    rw [hback, fix0 g hg hlow hdiag]
  · intro τ hτ
    rw [hback, tor0 τ hτ, map_smul]
end GlobalTheory.TameIwahori.PermCell
