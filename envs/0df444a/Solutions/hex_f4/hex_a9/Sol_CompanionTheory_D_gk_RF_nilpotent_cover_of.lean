-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.nilpotent_cover_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:54:44.537656+00:00
-- url     : https://prove2.me/submissions/b3ee7ac8-b516-4ba1-8602-24723cf67cea

import Definitions.hex_e4.hex_59.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_NilpotentSubgroupRepresentation
import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_b1.hex_ad.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_SecondOrderExpAtInfinitePlace
import Theorems.hex_ed.hex_5f.Thm_CompanionTheory_D_gk_RF_Jm_hermC
import Theorems.hex_a5.hex_fc.Thm_CompanionTheory_D_gk_RF_Jm_det
import Theorems.hex_74.hex_69.Thm_CompanionTheory_D_gk_RF_conj_xw
import Theorems.hex_9a.hex_52.Thm_CompanionTheory_D_gk_RF_second_order_exp_conj
import Theorems.hex_c6.hex_a9.Thm_CompanionTheory_D_gk_RF_norm_xw_le
import Theorems.hex_35.hex_96.Thm_CompanionTheory_D_gk_RF_norm_second_order_exp_sub_one_le
import Theorems.hex_ce.hex_dd.Thm_CompanionTheory_D_gk_RF_xw_add
import Theorems.hex_18.hex_bb.Thm_CompanionTheory_D_gk_RF_Wv_span
import Theorems.hex_a7.hex_0e.Thm_CompanionTheory_D_gk_RF_exists_denC
import Theorems.hex_b3.hex_8b.Thm_CompanionTheory_D_gk_RF_exists_gam
import Theorems.hex_86.hex_8a.Thm_CompanionTheory_D_gk_RF_split_cov
import Theorems.hex_d9.hex_17.Thm_CompanionTheory_D_gk_RF_atV_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Matrix MeasureTheory NumberField Topology
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows
variable (I : AutInst)
namespace CompanionTheory.D.gk.RF
theorem _root_.solution : Transp → GamSub → NilpAlg → NilpRep → NCover := by
  intro hT hG hA hR I M hM
  obtain ⟨c, hc1, hc⟩ := exists_denC I
  obtain ⟨Γ, hΓ, -⟩ := hG I M
  set k : ℕ := 2 * M * c with hk
  have hk0 : k ≠ 0 := by positivity
  set Kc : ℝ := 4 * I.n * k
  refine ⟨Kc + I.n * Kc ^ 2 + 1, by positivity, fun y d w s ρ hd hs hρ hsρ hw hW hc1 hc2 m hm => ?_⟩
  set W := Submodule.span I.E (Set.range w)
  have hperp := (hT I).2.2.2.1
  have hWv : ∀ v, Isot (Formalism.REAL.Jm (I.ε v)) (Wv I W v) := fun v => by
    rw [Isot, ← hperp]; exact Submodule.span_mono (Set.image_mono hW)
  have A := fun v => hA ℂ I.n _ _ (Jm_hermC (I.ε v)) (Jm_det _) (hWv v)
  have R := fun v => hR ℂ I.n _ _ (Jm_hermC (I.ε v)) (Jm_det _) (hWv v) d _ (Wv_span I v w)
  choose X hX hmX using fun v => (A v).2.1 (uMat (m v)) (m v).2 (hm v)
  choose b hb hXb using fun v => (R v).2.2.1 _ (hX v)
  obtain ⟨β, hβ, hβr⟩ := split_cov I hc2 hk0 b fun v i => by rw [hperp]; exact hb v i
  obtain ⟨γ₁, hγ₁, e₁⟩ := exists_gam I hT M c hc (fun i => (hw i).1) (fun i => (hβ i).1) hW fun i => (hβ i).2
  let X₁ := fun v => ∑ i, xw (Formalism.REAL.Jm (I.ε v)) (atV I v (w i)) ((k : ℂ) • atV I v (β i))
  have hX₁ : ∀ v, InL (Formalism.REAL.Jm (I.ε v)) (Wv I W v) (-X₁ v) := fun v =>
    ((A v).1 _ ((R v).1 _ fun i => Submodule.smul_mem _ _ (by rw [← hperp]; exact atV_mem I (hβ i).2 v))).2.2.2
  choose b' hb' hZ using fun v => (R v).2.2.2 _ ((A v).2.2.1 _ _ (hX₁ v) (hX v)).2.1
  obtain ⟨β', hβ', hβr'⟩ := split_cov I hc1 hk0 b' hb'
  obtain ⟨γ₂, hγ₂, e₂⟩ := exists_gam I hT M c hc (fun i => (hw i).1) (fun i => (hβ' i).1) hW fun i => hW (hβ' i).2
  let Z₁ := fun v => ∑ i, xw (Formalism.REAL.Jm (I.ε v)) (atV I v (w i)) ((k : ℂ) • atV I v (β' i))
  have hZ₁ : ∀ v, InZ (Formalism.REAL.Jm (I.ε v)) (Wv I W v) (-Z₁ v) := fun v =>
    ((A v).2.2.2 _ ((R v).2.1 _ fun i => Submodule.smul_mem _ _ (atV_mem I (hβ' i).2 v))).2.1
  have cen : ∀ v Y, InL (Formalism.REAL.Jm (I.ε v)) (Wv I W v) Y →
      InL (Formalism.REAL.Jm (I.ε v)) (Wv I W v) (-Z₁ v + Y) ∧ ex2 (-Z₁ v) * ex2 Y = ex2 (-Z₁ v + Y) := fun v Y hY => by
    obtain ⟨h1, -, h2⟩ := (A v).2.2.2 _ (hZ₁ v)
    obtain ⟨h3, -, h4⟩ := (A v).2.2.1 _ _ h1 hY
    rw [(h2 Y hY).1, (h2 Y hY).2, sub_zero, smul_zero, add_zero] at h4
    exact ⟨h3, h4⟩
  refine ⟨γ₂ * γ₁, by rw [← hΓ] at hγ₁ hγ₂ ⊢; exact Γ.mul_mem hγ₂ hγ₁, fun v => ?_, fun v i j => ?_⟩
  · show Lowers _ _ (uMat (γ₂ v) * uMat (γ₁ v) - 1)
    rw [e₁, e₂, (cen v _ (hX₁ v)).2]
    exact ((A v).1 _ (cen v _ (hX₁ v)).1).2.1
  · obtain ⟨h1, h2, h3⟩ := (A v).2.2.1 _ _ (hX₁ v) (hX v)
    have h4 := ((A v).2.2.1 _ _ h1 ((A v).2.2.2 _ h2).1).1
    let r : Fin d → Fin I.n → ℂ := fun i =>
      (b v i - (k : ℂ) • atV I v (β i)) + (b' v i - (k : ℂ) • atV I v (β' i))
    have e : -Z₁ v + (-X₁ v + X v + (2 : ℂ)⁻¹ • (-X₁ v * X v - X v * -X₁ v)) =
        ∑ i, xw (Formalism.REAL.Jm (I.ε v)) (atV I v (w i)) (r i) := by
      rw [hZ v]
      nth_rewrite 1 [hXb v]
      have : ∀ (u p q : Fin I.n → ℂ), xw (Formalism.REAL.Jm (I.ε v)) u (p - q) =
          xw (Formalism.REAL.Jm (I.ε v)) u p - xw (Formalism.REAL.Jm (I.ε v)) u q := fun u p q => by
        rw [eq_sub_iff_add_eq, ← xw_add, sub_add_cancel]
      simp only [r, xw_add, this, Finset.sum_add_distrib, Finset.sum_sub_distrib, X₁, Z₁]
      abel
    have e' : uMat ((y⁻¹ * (γ₂ * γ₁ * m) * y) v) =
        ex2 (∑ i, xw (Formalism.REAL.Jm (I.ε v)) (vecAt I y (w i) v) (uMat (y v)⁻¹ *ᵥ r i)) := by
      show uMat (y v)⁻¹ * (uMat (γ₂ v) * uMat (γ₁ v) * uMat (m v)) * uMat (y v) = _
      rw [e₁, e₂, hmX, Matrix.mul_assoc (ex2 _), h3, (cen v _ h4).2, e, second_order_exp_conj, Finset.mul_sum, Finset.sum_mul]
      simp only [conj_xw, vecAt]
    have hb1 : ∀ i j, ‖(∑ l, xw (Formalism.REAL.Jm (I.ε v)) (vecAt I y (w l) v) (uMat (y v)⁻¹ *ᵥ r l)) i j‖ ≤
        Kc * (s * ρ) := fun i j => by
      rw [Matrix.sum_apply]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (4 * k * (s * ρ)) fun l _ => ?_).trans ?_)
      · refine (norm_xw_le _ _ _ _).trans ?_
        have q1 := (norm_le_pi_norm _ v).trans (hw l).2
        have q2 : ‖uMat (y v)⁻¹ *ᵥ r l‖ ≤ 2 * (k * ρ) := by
          simp only [r]
          rw [mulVec_add]
          exact (norm_add_le _ _).trans (by linarith [hβr v l, hβr' v l])
        have := mul_le_mul q1 q2 (norm_nonneg _) hs
        linarith
      · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hd' : (d : ℝ) ≤ I.n := by exact_mod_cast hd
        have : 0 ≤ 4 * (k : ℝ) * (s * ρ) := by positivity
        calc (d : ℝ) * (4 * k * (s * ρ)) ≤ I.n * (4 * k * (s * ρ)) := mul_le_mul_of_nonneg_right hd' this
          _ = _ := by ring
    rw [e']
    refine (norm_second_order_exp_sub_one_le hb1 i j).trans ?_
    have h0 : 0 ≤ s * ρ := mul_nonneg hs hρ
    have h5 : (s * ρ) ^ 2 ≤ s * ρ := by nlinarith
    have h6 : (I.n : ℝ) * Kc ^ 2 * (s * ρ) ^ 2 ≤ I.n * Kc ^ 2 * (s * ρ) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    nlinarith
end CompanionTheory.D.gk.RF
