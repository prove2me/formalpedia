-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.Vac.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:48:26.120468+00:00
-- url     : https://prove2.me/submissions/badf62ba-012e-41c3-a92c-ed342fa3a2d5

import Mathlib
import Definitions.hex_ee.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BanachHol
import Definitions.hex_58.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacCore
import Theorems.hex_c9.hex_db.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_eventually_mem_ne
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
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
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.Doubling.flatSec_self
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
open Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.Vac
variable {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] (hDS : DslopeFam) (Γ : Subgroup G)
  (Λ : Set ((G → ℂ) → ℂ)) (T : (G → ℂ) → G → ℂ) (I1 : G → ℂ) (s₀ : ℂ) (B : Set ℂ) (hB : IsOpen B) (hs : s₀ ∈ B)
  (E : ℂ → G → ℂ) (cz : ℂ → ℂ) (k₀ : ℕ) (d1 : ℂ → ℂ)
include hB hs
namespace PositivityTheory.Rg.Sw.AbsSt.Vac
theorem _root_.solution {j : ℕ} (hDS : DslopeFam) (hP : PJ Γ T s₀ B E cz j) (hvan : ∀ g, ehat E s₀ j s₀ g = 0)
    (hcz : Continuous cz)
    (hTlin : ∀ (a : ℂ) (F F' : G → ℂ), Continuous F → Continuous F' → ∀ g, T (fun x => a * F x + F' x) g = a * T F g + T F' g)
    (hT0 : ∀ g, T (fun _ => 0) g = 0)
    (hTcont : ∀ F : ℂ → G → ℂ, ContinuousOn (fun y : ℂ × G => F y.1 y.2) (B ×ˢ univ) → (∀ g, DifferentiableOn ℂ (F · g) B) →
      ∀ g, ContinuousOn (fun z => T (F z) g) B) :
    PJ Γ T s₀ B E cz (j + 1) := by
  obtain ⟨hc1, hd1'⟩ := hDS G B s₀ (ehat E s₀ j) hB hs hP.1 hP.2.1 hvan
  have hrel : ∀ z ∈ B, z ≠ s₀ → ∀ g, ehat E s₀ (j + 1) z g = (z - s₀)⁻¹ * ehat E s₀ j z g := by
    intro z _ hne g
    show dslope (fun w => ehat E s₀ j w g) s₀ z = _
    rw [dslope_of_ne _ hne, slope_def_field, hvan g, sub_zero, div_eq_inv_mul]
  have hgen : ∀ z ∈ B, z ≠ s₀ → ∀ g, T (ehat E s₀ (j + 1) z) g = cz (z - s₀) * ehat E s₀ (j + 1) z g := by
    intro z hz hne g
    have hFc : Continuous (ehat E s₀ j z) :=
      hP.1.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hz, trivial⟩)
    have key : T (ehat E s₀ (j + 1) z) g = (z - s₀)⁻¹ * T (ehat E s₀ j z) g := by
      have h := hTlin ((z - s₀)⁻¹) (ehat E s₀ j z) (fun _ => 0) hFc continuous_const g
      rw [hT0 g, add_zero] at h
      rw [← h]
      congr 1
      funext x
      rw [hrel z hz hne x]
      simp
    rw [key, hP.2.2.2.2 z hz g, hrel z hz hne g]
    ring
  refine ⟨hc1, hd1', ?_, ?_, ?_⟩
  · intro z hz g
    by_cases hne : z = s₀
    · subst hne
      rw [hP.2.2.1 z hz g, hvan g, sub_self, mul_zero, zero_pow (Nat.succ_ne_zero j), zero_mul]
    · rw [hP.2.2.1 z hz g, hrel z hz hne g, pow_succ, mul_assoc, ← mul_assoc (z - s₀),
        mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_mul]
  · intro z hz γ hγ g
    by_cases hne : z = s₀
    · subst hne
      show dslope (fun w => ehat E z j w (γ * g)) z z = dslope (fun w => ehat E z j w g) z z
      rw [dslope_same, dslope_same]
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [hB.mem_nhds hz] with w hw
      exact hP.2.2.2.1 w hw γ hγ g
    · rw [hrel z hz hne, hrel z hz hne, hP.2.2.2.1 z hz γ hγ g]
  · intro z hz g
    by_cases hne : z = s₀
    · subst hne
      have hA : ContinuousOn (fun w => T (ehat E z (j + 1) w) g) B := hTcont _ hc1 hd1' g
      have hBc : ContinuousAt (fun w => cz (w - z) * ehat E z (j + 1) w g) z :=
        ((hcz.comp (continuous_id.sub continuous_const)).continuousAt).mul
          ((hd1' g).continuousOn.continuousAt (hB.mem_nhds hz))
      have hlim1 := (hA.continuousAt (hB.mem_nhds hz)).tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
      have hlim2 := hBc.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
      have heq : (fun w => T (ehat E z (j + 1) w) g) =ᶠ[𝓝[≠] z] (fun w => cz (w - z) * ehat E z (j + 1) w g) := by
        filter_upwards [eventually_mem_ne z B hB hz] with w hw
        exact hgen w hw.1 hw.2 g
      exact tendsto_nhds_unique (hlim1.congr' heq) hlim2
    · exact hgen z hz hne g
end PositivityTheory.Rg.Sw.AbsSt.Vac
