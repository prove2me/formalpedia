-- Prove2me | solution 1 for GlobalTheory.HerrClass.clK_natural
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:52:40.604559+00:00
-- url     : https://prove2.me/submissions/11a245eb-a595-40d8-85a2-5b93dbe443fa

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace
import Theorems.hex_f5.hex_50.Thm_GlobalTheory_HerrClass_coc_ext
import Theorems.hex_9b.hex_b7.Thm_GlobalTheory_HerrClass_one_tmul_inj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open GlobalTheory GlobalTheory.HerrClass
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
variable {S : Sit}
namespace GlobalTheory.HerrClass
theorem _root_.solution (E : S.Comparison₂) (hinj : Function.Injective (algebraMap S.O S.RW)) (hF : FNatW S)
    (h2 : S.PD.p = 2 → S.W.DelF = {1})
    (hden : ∀ U : Subgroup S.G, IsClosed (U : Set S.G) →
      (∀ g, (S.W.resΓ g ∈ S.W.DelF ∨ S.W.resΓ g = S.W.gamK) → g ∈ U) → ∀ g, g ∈ U)
    (T T' : LocLat S.G S.Qp S.LL S.O) [T2Space T'.V] (f : LatHom T.L T'.L) (pr : S.W.wachCocyclesDelta T)
    (pr' : S.W.wachCocyclesDelta T')
    (h : (pr' : S.W.DD T' × S.W.DD T') = (S.W.map f (pr : S.W.DD T × S.W.DD T).1,
        S.W.map f (pr : S.W.DD T × S.W.DD T).2)) :
    S.W.clK T' pr' = f.H1map (S.W.clK T pr) := by
  have hi := one_tmul_inj hinj T'
  set F : TW S.RW T →ₗ[S.O] TW S.RW T' := TensorProduct.map (LinearMap.id : S.RW →ₗ[S.O] S.RW)
      ((f.f.restrictScalars S.O).restrict f.T_le) with hFd
  have hFφ : ∀ x, TWmap S.φR T' (F x) = F (TWmap S.φR T x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w t => simp [hFd, TWmap]
  have hFg : ∀ g x, TWact (S.gR g) T' g (F x) = F (TWact (S.gR g) T g x) := by
    intro g x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w t =>
      simp only [hFd, TWact, TensorProduct.map_tmul, LinearMap.id_apply]
      congr 1
      apply Subtype.ext
      exact (f.equiv g t).symm
  obtain ⟨b, -, hb⟩ := (hF T).1 (E.jD T (pr : S.W.DD T × S.W.DD T).1) trivial
  obtain ⟨c, hc, hc'⟩ := E.clK_def h2 T pr b hb
  obtain ⟨d, hd, hd'⟩ := E.clK_def h2 T' pr' (F b) (by
    rw [hFφ, ← map_sub, hb, h, E.jD_map])
  rw [← hc, ← hd]
  have : d = ⟨f.post c, f.post_Z1T c c.2⟩ := by
    apply Subtype.ext
    refine coc_ext T' T'.ρ _ hden _ _ d.2.1 (f.post_Z1T c c.2).1 fun g hg => ?_
    have h5 := hc' g ⟨_, c.2.2 g (Set.mem_univ g)⟩ rfl
    have h6 := hd' g ⟨_, d.2.2 g (Set.mem_univ g)⟩ rfl
    have h7 : (⟨_, d.2.2 g (Set.mem_univ g)⟩ : ↥T'.L.T) =
        (f.f.restrictScalars S.O).restrict f.T_le ⟨_, c.2.2 g (Set.mem_univ g)⟩ := by
      apply hi
      change _ = F ((1 : S.RW) ⊗ₜ[S.O] _)
      rcases hg with hg | hg
      · rw [h5.1 hg, map_neg, map_sub, ← hFg]; exact h6.1 hg
      · rw [h5.2 hg, map_sub, map_sub, ← hFg, ← E.jD_map]
        refine (h6.2 hg).trans ?_
        rw [h]
    exact congrArg Subtype.val h7
  rw [this]; rfl
end GlobalTheory.HerrClass
