-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MassDataX.SDL.isSDLoc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:42:07.503962+00:00
-- url     : https://prove2.me/submissions/cedc4ddf-3109-4f51-96e1-6bf00abe7a71

import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_d8.hex_b4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SelfDualLoc
import Definitions.hex_f9.hex_84.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InclR
import Definitions.hex_c0.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXSDLoc
import Theorems.hex_ad.hex_e7.Thm_Formalism_L2_SG_Pf_MassDataX_SDL_swVv_injective
import Theorems.hex_b9.hex_82.Thm_Formalism_L2_SG_Pf_MassDataX_SDL_swVv_surjective
import Theorems.hex_6d.hex_93.Thm_Formalism_L2_SG_Pf_MassDataX_SDL_hR_swap
import Theorems.hex_c8.hex_e4.Thm_Formalism_L2_SG_Pf_MassDataX_SDL_swp_mem_oev
import Theorems.hex_f3.hex_1c.Thm_Formalism_L2_SG_Pf_MassDataX_SDL_oev_swp
import Theorems.hex_6e.hex_68.Thm_Formalism_L2_SG_Pf_MassDataX_SDL_swVv_mem_latLoc
import Theorems.hex_61.hex_9f.Thm_Formalism_L2_SG_Pf_MassDataX_SDL_latLoc_swVv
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
import Theorems.hex_50.hex_db.Thm_self_dual_local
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
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MassDataX Formalism.L2.SG.Pf.MassDataX.SDL
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (Lb : Submodule (𝓞 E) (Fin n → E))
namespace Formalism.L2.SG.Pf.MassDataX.SDL
theorem _root_.solution (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) (hfg : Lb.FG)
    (hint : ∀ x ∈ Lb, ∀ y ∈ Lb, PI.SelfDualLoc.hform (σ : E →+* E) J x y ∈ PI.SelfDualLoc.intOE E)
    (hdual : ∀ y : Fin n → E, (∀ x ∈ Lb, PI.SelfDualLoc.hform (σ : E →+* E) J x y ∈ PI.SelfDualLoc.intOE E) → y ∈ Lb) :
    IsSDLoc σ J v (Lb : Set (Fin n → E)) := by
  have hT : ((1 : ℕ) : 𝓞 F) ∉ v.asIdeal := by
    rw [Nat.cast_one]; exact fun h => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have key := self_dual_local F E n σ J v Lb 1 (Module.Finite.iff_fg.2 hfg) hint
    (fun y hy => by simpa using hdual y hy) hT
  intro y'
  obtain ⟨y, rfl⟩ := swVv_surjective (E := E) v y'
  have hlat : swVv v y ∈ latLoc v (Lb : Set (Fin n → E)) ↔
      y ∈ PI.SelfDualLoc.latS (F := F) (Fv F v) (Sv (E := E) v) Lb := by
    constructor
    · intro h
      obtain ⟨z, hz, e⟩ := latLoc_swVv v Lb h
      rwa [← swVv_injective v e]
    · exact swVv_mem_latLoc v Lb
  rw [hlat, key]
  constructor
  · intro h x' hx'
    obtain ⟨z, hz, rfl⟩ := latLoc_swVv v Lb hx'
    rw [hR_swap]
    exact swp_mem_oev v (h z hz)
  · intro h z hz
    have h1 := h (swVv v z) (swVv_mem_latLoc v Lb hz)
    rw [hR_swap] at h1
    obtain ⟨s, hs, e⟩ := oev_swp v h1
    rwa [← (swp v).injective e]
end Formalism.L2.SG.Pf.MassDataX.SDL
