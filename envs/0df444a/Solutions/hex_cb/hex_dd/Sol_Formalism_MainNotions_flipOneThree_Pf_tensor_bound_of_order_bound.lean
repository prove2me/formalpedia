-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.tensor_bound_of_order_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:38:25.236882+00:00
-- url     : https://prove2.me/submissions/4a7bd878-a114-4039-8232-eea717856054

import Definitions.hex_fc.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfIndex
import Definitions.hex_7b.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TensorBoundOfOrderBound
import Theorems.hex_29.hex_84.Thm_Formalism_MainNotions_flipOneThree_Pf_dual_bases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b7.hex_6e.Thm_Formalism_MainNotions_flipOneThree_Pf_Ar_add
import Theorems.hex_33.hex_7f.Thm_Formalism_MainNotions_flipOneThree_Pf_CCL_other
import Theorems.hex_5a.hex_45.Thm_Formalism_MainNotions_flipOneThree_Pf_FactorsLE_of_index
import Theorems.hex_45.hex_07.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_p_eq
import Theorems.hex_7b.hex_2b.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_w_ne
import Theorems.hex_cb.hex_f1.Thm_Formalism_MainNotions_flipOneThree_Pf_mem_scale_scale
import Theorems.hex_47.hex_46.Thm_Formalism_MainNotions_flipOneThree_Pf_mu_scale
import Theorems.hex_6f.hex_d9.Thm_Formalism_MainNotions_flipOneThree_Pf_nu_scale
import Theorems.hex_40.hex_1e.Thm_Formalism_MainNotions_flipOneThree_Pf_othW_dom
import Theorems.hex_28.hex_5b.Thm_Formalism_MainNotions_flipOneThree_Pf_scale_mono
import Theorems.hex_b5.hex_70.Thm_Formalism_MainNotions_flipOneThree_Pf_scale_scale_mem
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_c7.hex_97.Thm_P2M_Formalism_MainNotions_flipOneThree_Pf_CCL__other_e0309fd683e6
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (hTen : RestTensor) (hOrd : RestOrdBound) (hD3 : DualHeightBasis) (hIncl : DualHeightInclusion) : ResidueClassCount := by
  classical
  intro p n' R m TT ccl aw bw lam0 hBase hDom t c₃ D κ hc hρ e he
  obtain ⟨μ, ν, hν, hHL, hHLe, hdim⟩ := hTen p n' R m TT lam0 hDom
  have hdomO : IsDominant (othW TT lam0) := othW_dom hDom
  have hsmall : ∀ s i, |othW TT lam0 s i| ≤ (ccl : ℤ) := by
    intro s i
    unfold othW
    split_ifs with hs
    · simp
    · exact (hBase s).2 hs i
  set wK : R.Kf := algebraMap R.O R.Kf R.w with hwK
  have hw : wK ≠ 0 := R.w_ne
  obtain ⟨r, ρ, hr, hρm, hrρ⟩ := dual_bases R hD3 (othW TT lam0) hdomO e he
  have hA := Ar_add TT lam0

  have hsrc : ∀ F ∈ CCL R (topW TT lam0) t c₃ e, ∀ a, μ F (r a) ∈ CCL R lam0 (t + (2 * n' * ccl)) (c₃ - (2 * n' * ccl)) e := by
    intro F hF a
    have hr0 := (hOrd p n' R m (othW TT lam0) ccl hdomO hsmall e he).1 (hr a)
    refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
    · have h1 := mu_scale μ hF.1.1 hr0
      rw [← hHL e.src he.1, ← zpow_add₀ hw] at h1
      have : -(t : ℤ) + -((2 * n' * ccl : ℕ) : ℤ) = -((t + (2 * n' * ccl) : ℕ) : ℤ) := by push_cast; ring
      rwa [this] at h1
    · have h1 := mu_scale μ hF.1.2 (hr a)
      rw [← hHLe e he, ← zpow_add₀ hw] at h1
      have : -Ar 1 (topW TT lam0) + -Ar 1 (othW TT lam0) = -Ar 1 lam0 := by rw [hA]; ring
      rwa [this] at h1
    · rw [Submodule.mem_iInf]
      intro e'
      rw [Submodule.mem_iInf]
      rintro ⟨h1, h2, h3⟩
      have hF' := scale_scale_mem (CCL_other R (topW TT lam0) t c₃ e e' h1 h2 h3 hF)
      have hinc := (hIncl p n' R.W R.Qq R.O R.Kf R.ι R.σ R.jO R.w R.std.1 m 1 (othW TT lam0) hdomO e' h1).1
      rw [h2] at hinc
      have hr1 := scale_scale_mem (scale_mono _ hinc hr0)
      have h4 := mu_scale μ hF' hr1
      rw [← hHLe e' h1] at h4
      apply mem_scale_scale
      have : wK ^ (c₃ : ℤ) * wK ^ (-Ar 1 (topW TT lam0)) *
          (wK ^ (-((2 * n' * ccl : ℕ) : ℤ)) * wK ^ (-Ar 1 (othW TT lam0))) =
          wK ^ ((c₃ - (2 * n' * ccl) : ℕ) : ℤ) * wK ^ (-Ar 1 lam0) := by
        rw [← zpow_add₀ hw, ← zpow_add₀ hw, ← zpow_add₀ hw, ← zpow_add₀ hw, hA, Nat.cast_sub hc]
        congr 1
        ring
      rwa [this] at h4

  have htst : ∀ G ∈ CCL' R (topW TT lam0) t c₃ e, ∀ a, ν G (ρ a) ∈ CCL' R lam0 (t + (2 * n' * ccl)) (c₃ - (2 * n' * ccl)) e := by
    intro G hG a
    have hr0 := (hOrd p n' R m (othW TT lam0) ccl hdomO hsmall e he).2 (hρm a)
    refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
    · have h1 := nu_scale μ ν hν hG.1.1 hr0
      rw [← hHL e.tgt he.2.1, ← zpow_add₀ hw] at h1
      have : -(t : ℤ) + -((2 * n' * ccl : ℕ) : ℤ) = -((t + (2 * n' * ccl) : ℕ) : ℤ) := by push_cast; ring
      rwa [this] at h1
    · have h1 := nu_scale μ ν hν hG.1.2 (hρm a)
      rw [← hHLe e he, ← zpow_add₀ hw] at h1
      have : -Ar 1 (topW TT lam0) + -Ar 1 (othW TT lam0) = -Ar 1 lam0 := by rw [hA]; ring
      rwa [this] at h1
    · rw [Submodule.mem_iInf]
      intro e'
      rw [Submodule.mem_iInf]
      rintro ⟨h1, h2, h3⟩
      have hG' := scale_scale_mem (CCL'_other R (topW TT lam0) t c₃ e e' h1 h2 h3 hG)
      have hinc := (hIncl p n' R.W R.Qq R.O R.Kf R.ι R.σ R.jO R.w R.std.1 m 1 (othW TT lam0) hdomO e' h1).2
      rw [h2] at hinc
      have hr1 := scale_scale_mem (scale_mono _ hinc hr0)
      have h4 := nu_scale μ ν hν hG' hr1
      rw [← hHLe e' h1] at h4
      apply mem_scale_scale
      have : wK ^ (c₃ : ℤ) * wK ^ (-Ar 1 (topW TT lam0)) *
          (wK ^ (-((2 * n' * ccl : ℕ) : ℤ)) * wK ^ (-Ar 1 (othW TT lam0))) =
          wK ^ ((c₃ - (2 * n' * ccl) : ℕ) : ℤ) * wK ^ (-Ar 1 lam0) := by
        rw [← zpow_add₀ hw, ← zpow_add₀ hw, ← zpow_add₀ hw, ← zpow_add₀ hw, hA, Nat.cast_sub hc]
        congr 1
        ring
      rwa [this] at h4

  have hbe : ∀ F G a b, be p 1 lam0 (μ F (r a)) (ν G (ρ b)) =
      be p 1 (topW TT lam0) F G * (if a = b then 1 else 0) := by
    intro F G a b
    rw [← hrρ a b]
    unfold be
    have hp0 : (p : R.Kf) ≠ 0 := by rw [R.p_eq]; exact pow_ne_zero _ hw
    rw [map_smul, hν, map_smul, map_smul, hA, zpow_add₀ hp0]
    simp only [smul_eq_mul]
    ring
  obtain ⟨nT, hnT, hfac⟩ := hρ e he
  refine ⟨nT * (dimV R.Kf (othW TT lam0)), ?_, ?_⟩
  · have h1 : dL R lam0 = dL R (topW TT lam0) * (dimV R.Kf (othW TT lam0)) := by
      unfold dL
      rw [hdim]
      push_cast
      ring
    rw [h1, ← mul_assoc]
    push_cast
    exact mul_le_mul_of_nonneg_right hnT (Nat.cast_nonneg _)
  · rcases hfac with h0 | ⟨x, y, hx, hy, z, M, hz, hv, hM⟩
    · exact Or.inl (by rw [h0, zero_mul])
    · refine FactorsLE_of_index (I := Fin nT × Fin (dimV R.Kf (othW TT lam0))) (nT * (dimV R.Kf (othW TT lam0))) (by simp)
        (fun i => μ (x i.1) (r i.2)) (fun l => ν (y l.1) (ρ l.2)) (fun i => hsrc _ (hx i.1) i.2)
        (fun l => htst _ (hy l.1) l.2) z (Matrix.of fun l j => if l.2 = j.2 then M l.1 j.1 else 0) hz hv ?_
      rintro ⟨i, a⟩ ⟨j, b⟩
      rw [Fintype.sum_prod_type]
      simp only [hbe, Matrix.of_apply]
      have h2 : ∀ l : Fin nT, ∑ b' : Fin (dimV R.Kf (othW TT lam0)), be p 1 (topW TT lam0) (x i) (y l) * (if a = b' then 1 else 0) *
          algebraMap R.O R.Kf (if b' = b then M l j else 0) =
          if a = b then be p 1 (topW TT lam0) (x i) (y l) * algebraMap R.O R.Kf (M l j) else 0 := by
        intro l
        rw [Finset.sum_eq_single a]
        · by_cases hab : a = b <;> simp [hab]
        · intro b' _ hb'
          simp [Ne.symm hb']
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [h2]
      by_cases hab : a = b
      · subst hab
        simp only [if_true]
        rw [hM i j]
        by_cases hij : i = j
        · subst hij; simp
        · have : ((i, a) : Fin nT × Fin (dimV R.Kf (othW TT lam0))) ≠ (j, a) := fun h => hij (Prod.mk.inj h).1
          rw [if_neg hij, if_neg this]
      · have : ((i, a) : Fin nT × Fin (dimV R.Kf (othW TT lam0))) ≠ (j, b) := fun h => hab (Prod.mk.inj h).2
        simp [hab, this]
end Formalism.MainNotions.flipOneThree.Pf
