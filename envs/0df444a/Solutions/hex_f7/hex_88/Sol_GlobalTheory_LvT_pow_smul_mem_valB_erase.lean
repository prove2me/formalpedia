-- Prove2me | solution 1 for GlobalTheory.LvT.pow_smul_mem_valB_erase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:37:53.467244+00:00
-- url     : https://prove2.me/submissions/a2f3e8ec-7ac3-4d9d-ab9d-d0fc3cb1775a

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_6d.hex_13.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_NablaLTwist
import Definitions.hex_a6.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimePowSmulMemValueLatticeErase
import Theorems.hex_89.hex_c0.Thm_GlobalTheory_LvT_KerLat_roundL_coe
import Theorems.hex_a9.hex_74.Thm_GlobalTheory_LvT_KerLat_roundAct_map
import Theorems.hex_6e.hex_b3.Thm_GlobalTheory_LvT_KerLat_roundAct_mem
import Theorems.hex_a8.hex_ea.Thm_GlobalTheory_LvT_KerLat_diag_step
import Theorems.hex_f2.hex_1e.Thm_GlobalTheory_LvT_KerLat_frame_ker_decomp
import Theorems.hex_8c.hex_ba.Thm_GlobalTheory_LvT_KerLat_ten_update_mem
import Theorems.hex_4d.hex_09.Thm_GlobalTheory_LvT_KerLat_map_int_mem
import Theorems.hex_74.hex_95.Thm_Formalism_BasicNotions_factSqActMul
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b2.hex_52.Thm_Formalism_MainNotions_product_first_zeroth_parts_blk_ten
import Theorems.hex_33.hex_8c.Thm_Formalism_MainNotions_product_first_zeroth_parts_delSq_wSh
import Theorems.hex_1a.hex_be.Thm_Formalism_MainNotions_product_first_zeroth_parts_tenM_apply
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT MvPolynomial KerLat
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw tenM tenM_apply blk_ten delSq_wSh)
namespace GlobalTheory.LvT
theorem _root_.solution : ∀ (D : D7) (u : D.what₂.Word) (X : Ch D u) (i : ℕ) (M : PtModel X i) (Co : M.Coord), Co.Ok → ∀ w, OverT X w → X.fm.seenP w = true → ∀ (V : Finset X.A.vT) (v : X.A.vT), v ∈ V → ∀ p, ∀ y ∈ Co.valB w V p, ((X.A.T : ℂ) ^ (PtModel.lamT X i (X.fm.tauOf w v)).w ⟨0, D.R.N_pos i⟩) • y ∈ Co.valB w (V.erase v) p := by
  intro D u X i M Co _ w hw hs V v hv p y hy
  obtain ⟨h, hh, z, hz, hy⟩ := hy
  have hhv := hh v
  rw [if_neg (fun h' => h'.2 hv)] at hhv
  obtain ⟨h₁, k, hf, hdec⟩ := frame_ker_decomp (D.R.N_pos i) (p.2 v) (h v) hhv
  let ψ : (M.Lc v).K →+* ℂ := D.what₂.embLL.comp (Co.j w v)
  let φ : (M.Lc v).O →+* ℂ := ψ.comp (M.Lc v).O.subtype
  have hφ : ∀ a, ∃ s ∈ Ow D w, φ a = D.what₂.embLL s :=
    fun a => ⟨Co.j w v a, (Co.j_int w hw v a).2 a.2, rfl⟩
  have hT : (X.A.T : ℂ) ≠ 0 := by
    have := (M.Lc v).q_ne
    intro h0
    apply this
    exact (congrArg Nat.cast (Nat.cast_eq_zero.1 h0)).trans Nat.cast_zero
  have hmv0 : ∀ g : ∀ v, GL (Fin (D.R.N i)) (M.Lc v).K,
      Co.mv w g (X.fm.tauOf w v) = Matrix.GeneralLinearGroup.map ψ (g v) := by
    intro g
    have : ∀ v', v' = v → Matrix.GeneralLinearGroup.map (D.what₂.embLL.comp (Co.j w v')) (g v') =
        Matrix.GeneralLinearGroup.map ψ (g v) := by
      rintro _ rfl; rfl
    simp only [PtModel.Coord.mv, hs, if_true]
    exact this _ (Equiv.symm_apply_apply _ _)
  have hmv1 : ∀ τ, τ ≠ X.fm.tauOf w v → Co.mv w (Function.update h v h₁) τ = Co.mv w h τ := by
    intro τ hτ
    have hne : (X.fm.tauOf w).symm τ ≠ v := fun e => hτ (by rw [← e, Equiv.apply_symm_apply])
    simp only [PtModel.Coord.mv, Function.update_of_ne hne]
  have hdq : Matrix.GeneralLinearGroup.map ψ (dq (M.Lc v).K (D.R.N_pos i) (Units.mk0 _ (M.Lc v).q_ne)) =
      dq ℂ (D.R.N_pos i) (Units.mk0 _ hT) := by
    apply Units.ext
    show (Matrix.diagonal _).map ψ = Matrix.diagonal _
    rw [Matrix.diagonal_map (map_zero _)]
    congr 1
    funext a
    by_cases ha : a = ⟨0, D.R.N_pos i⟩
    · subst ha; simp
    · simp [Function.update_of_ne ha]
  have hmov : ∀ (g : ∀ v, GL (Fin (D.R.N i)) (M.Lc v).K) f, Co.mov w g (ten f) =
      ten fun τ => roundAct ℂ _ (PtModel.lamT X i τ) (Co.mv w g τ) (f τ) := fun g f =>
    blk_ten (fun τ => roundL ℂ _ (PtModel.lamT X i τ) (Co.mv w g τ)) f
  have key : ∀ z ∈ IntSpan D w (X.fm.lam i), ∃ z' ∈ IntSpan D w (X.fm.lam i),
      ((X.A.T : ℂ) ^ (PtModel.lamT X i (X.fm.tauOf w v)).w ⟨0, D.R.N_pos i⟩) • Co.mov w h z =
        Co.mov w (Function.update h v h₁) z' := by
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨r, f, hr, hfm, rfl⟩ := hz
      have e0 : delSq (M.Lc v).O _ (PtModel.lamT X i (X.fm.tauOf w v)) =
          delSq (M.Lc v).O _ (X.fm.lam i (X.fm.tauOf w v)) := delSq_wSh _ _ _
      have m1 := map_int_mem (M.Lc v).O _ (hfm (X.fm.tauOf w v))
      rw [← e0] at m1
      obtain ⟨g', hg', eg⟩ := diag_step φ (D.R.N_pos i) _ X.A.T (Units.mk0 _ hT) rfl _ (roundAct_mem _ _ k _ m1)
      rw [e0] at hg'
      refine ⟨_, ten_update_mem D w (X.fm.lam i) φ hφ f hfm _ g' hg' r hr, ?_⟩
      rw [map_smul, map_smul, smul_comm, hmov, hmov]
      congr 1
      rw [← tenM_apply, ← tenM_apply, ← Function.update_eq_self (X.fm.tauOf w v)
        (fun τ => roundAct ℂ _ (PtModel.lamT X i τ) (Co.mv w h τ) (map (Int.castRingHom ℂ) (f τ))),
        ← MultilinearMap.map_update_smul]
      congr 1
      funext τ
      by_cases hτ : τ = X.fm.tauOf w v
      · subst hτ
        simp only [Function.update_self]
        rw [hmv0, hmv0, Function.update_self, ← eg, ← roundAct_map, map_map,
          RingHom.ext_int (φ.comp _) (Int.castRingHom ℂ), hdec, map_mul, map_mul, hdq,
          (factSqActMul ℂ _ _ _ _ _).2, (factSqActMul ℂ _ _ _ _ _).2,
          ← roundL_coe ℂ _ _ (Matrix.GeneralLinearGroup.map ψ h₁)]
        simp only [map_smul]
        rfl
      · simp only [Function.update_of_ne hτ, hmv1 τ hτ]
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨a', ha', ea⟩ := ha
      obtain ⟨b', hb', eb⟩ := hb
      exact ⟨a' + b', add_mem ha' hb', by rw [map_add, map_add, smul_add, ea, eb]⟩
    | neg a _ ha =>
      obtain ⟨a', ha', ea⟩ := ha
      exact ⟨-a', neg_mem ha', by rw [map_neg, map_neg, smul_neg, ea]⟩
  obtain ⟨z', hz', ez⟩ := key z hz
  refine ⟨Function.update h v h₁, fun v' => ?_, z', hz', by rw [map_smul, hy, ez]⟩
  by_cases hv' : v' = v
  · subst hv'
    rw [Function.update_self, if_pos ⟨hs, Finset.notMem_erase _ _⟩]
    exact hf
  · rw [Function.update_of_ne hv']
    have := hh v'
    simpa only [Finset.mem_erase, ne_eq, hv', not_false_eq_true, true_and] using this
end GlobalTheory.LvT
