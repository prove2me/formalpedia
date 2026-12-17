-- Prove2me | solution 1 for GlobalTheory.TorRef.Unif.uniformSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:19:53.436057+00:00
-- url     : https://prove2.me/submissions/32ab3175-97aa-4c08-8aca-40ac0c4dea99

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_3a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialMapHolds
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_ad.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPhiDivNsmul
import Definitions.hex_43.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsSide
import Definitions.hex_34.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SurjectiveOfFiniteLift
import Definitions.hex_b2.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolPull
import Definitions.hex_2e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolOfFiniteSurjective
import Definitions.hex_68.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformHolds
import Theorems.hex_15.hex_60.Thm_GlobalTheory_TorRef_Unif_isTwInv_comb
import Theorems.hex_12.hex_a1.Thm_GlobalTheory_TorRef_Unif_exists_common_pair
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_88.hex_1e.Thm_Formalism_L2_FormalSeriesBounds_Cart_Good_comb
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5b.hex_28.Thm_GlobalTheory_AffineCover_exists_cover
import Theorems.hex_d9.hex_d8.Thm_GlobalTheory_Algebraise_exists_cover
import Theorems.hex_62.hex_2b.Thm_GlobalTheory_AmpleDown_isPol_of_finite_surjective
import Theorems.hex_fa.hex_45.Thm_GlobalTheory_AmpleSpread_exists_cover
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_5a.hex_33.Thm_GlobalTheory_CoeffRings_coeff_isDedFrac
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_d9.hex_a0.Thm_GlobalTheory_GenericKTriv_exists_cover
import Theorems.hex_6b.hex_da.Thm_GlobalTheory_IsAmpleLB_exists_cover
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_fc.hex_42.Thm_GlobalTheory_LevelQuotRep_exists_cover
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_c0.hex_96.Thm_GlobalTheory_LvCover_exists_cover
import Theorems.hex_61.hex_3a.Thm_GlobalTheory_ModelSurj_surjective_of_finite_lift
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_47.hex_61.Thm_GlobalTheory_PolFin_isLB_detLie_of_polOf
import Theorems.hex_92.hex_f6.Thm_GlobalTheory_PolPull_isPol_pull
import Theorems.hex_5c.hex_77.Thm_GlobalTheory_PolScale_isTwInv_comb
import Theorems.hex_bd.hex_e1.Thm_GlobalTheory_ProductAcyclic_exists_cover
import Theorems.hex_e6.hex_f3.Thm_GlobalTheory_RaisedAmple_exists_cover
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_fe.hex_12.Thm_GlobalTheory_TorRef_polMapSt
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_36.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.Unif
namespace GlobalTheory.TorRef.Unif
theorem _root_.solution : UniformSt := by
  have hM : PolMapSt := GlobalTheory.TorRef.polMapSt
  intro E _ _ _ H D _ Xo ψ φ k Z hψ hφ hZ
  by_cases h : ∃ (l : Level H) (c : Coeff l), ∀ p : ℕ, p.Prime → l.GoodAt p
  swap
  · exact ⟨1, 1, one_pos, one_pos, fun l c hg => (h ⟨l, c, hg⟩).elim⟩
  obtain ⟨l₀, c₀, h₀⟩ := h
  obtain ⟨b₀, N₀, T₀, hb₀, hN₀, hr₀⟩ := (hZ l₀ c₀ h₀).1
  refine ⟨N₀ * (T₀ + 1), b₀, Nat.mul_pos hN₀ (Nat.succ_pos _), hb₀, fun l c hg => ?_⟩
  obtain ⟨BD₀, hBD₀⟩ := hr₀ (T₀ + 1) (Nat.le_succ _)
  have hβ : ∀ (l : Level H) (c : Coeff l), IsDedFrac (algebraMap (𝓞 c.F) c.F) ∧ Algebra.FiniteType ℤ (𝓞 c.F) :=
    fun l c => ⟨(GlobalTheory.CoeffRings.coeff_isDedFrac E H l c).1, (GlobalTheory.CoeffRings.coeff_isDedFrac E H l c).2.1⟩
  obtain ⟨l', c', hg', b₁, b₂, r₁, r₂, ν₁, ν₂, hb₁, hb₂, hr₁, hr₂, hc₁, hc₂⟩ := GlobalTheory.LvCover.exists_cover E H D Xo Z l c hg l₀ c₀ h₀

  obtain ⟨A, B, -, -, ⟨P', hP'⟩, ⟨P₀, hP₀⟩⟩ := exists_common_pair (Z l' c' hg') (Z l₀ c₀ h₀) hψ hφ (hZ l' c' hg').1
    (hZ l' c' hg').2 (hZ l₀ c₀ h₀).1 (hZ l₀ c₀ h₀).2
  obtain ⟨π₂, hπ₂, mu₂, hf₂, hj₂, -, -⟩ := hM E H D l₀ l' (Xo l₀) (Xo l') c₀ c' _ _ _ _ (Z l₀ c₀ h₀) (Z l' c' hg') P₀ P'
    (comb A ψ B φ) (A * k) b₂ (RingEquiv.refl _) r₂ ν₂ (hβ l₀ c₀).1 (hβ l' c').1 (hβ l' c').2 (isTwInv_comb A B hψ hφ) rfl
    hP₀ hP' hc₂
  obtain ⟨BD', hBD'⟩ := (hZ l' c' hg').2 (N₀ * (T₀ + 1)) b₀
  have k' := GlobalTheory.PolPull.isPol_pull E H D l₀ l' (Xo l₀) (Xo l') c₀ c' (Z l₀ c₀ h₀) (Z l' c' hg') BD₀ BD' _ _ b₂ _ r₂ ν₂ π₂ hπ₂ mu₂
    (isTwInv_comb _ _ hψ hφ) rfl hf₂ hj₂ hBD₀ hBD'

  obtain ⟨A', B', -, -, ⟨Q, hQ⟩, ⟨Q', hQ'⟩⟩ := exists_common_pair (Z l c hg) (Z l' c' hg') hψ hφ (hZ l c hg).1
    (hZ l c hg).2 (hZ l' c' hg').1 (hZ l' c' hg').2
  obtain ⟨π₁, hπ₁, mu₁, hf₁, hj₁, -, -⟩ := hM E H D l l' (Xo l) (Xo l') c c' _ _ _ _ (Z l c hg) (Z l' c' hg') Q Q'
    (comb A' ψ B' φ) (A' * k) b₁ (RingEquiv.refl _) r₁ ν₁ (hβ l c).1 (hβ l' c').1 (hβ l' c').2 (isTwInv_comb A' B' hψ hφ)
    rfl hQ hQ' hc₁
  have hs := GlobalTheory.ModelSurj.surjective_of_finite_lift E H D l l' (Xo l) (Xo l') c c' (Z l c hg) (Z l' c' hg') b₁ r₁ π₁ hπ₁ hb₁ hf₁ hj₁ hr₁
  obtain ⟨BD, hBD⟩ := (hZ l c hg).2 (N₀ * (T₀ + 1)) b₀
  exact ⟨BD, GlobalTheory.AmpleDown.isPol_of_finite_surjective E H D l l' (Xo l) (Xo l') c c' (Z l c hg) (Z l' c' hg') BD BD' _ _ b₁ _ r₁ ν₁ π₁ hπ₁ mu₁
    (isTwInv_comb _ _ hψ hφ) rfl hb₁ hf₁ hj₁ hs
    (CechPic.isLB_tens (isLB_lbPow (CechPic.isLB_dual (PolFin.isLB_detLie_of_polOf hQ.2.isLB)) _)
      (CechPic.isLB_dual BD.isLB_lb)) k' hBD⟩
end GlobalTheory.TorRef.Unif
