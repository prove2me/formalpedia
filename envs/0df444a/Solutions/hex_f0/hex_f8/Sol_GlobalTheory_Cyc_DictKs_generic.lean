-- Prove2me | solution 1 for GlobalTheory.Cyc.DictKs.generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:36:13.114574+00:00
-- url     : https://prove2.me/submissions/64091032-251b-4054-bb98-a70a7bf17176

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_cd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocLatV
import Theorems.hex_eb.hex_1d.Thm_GlobalTheory_Cyc_DictKs_onT_surj
import Theorems.hex_9f.hex_00.Thm_GlobalTheory_Cyc_DictKs_onT_exact
import Theorems.hex_d3.hex_7b.Thm_GlobalTheory_Cyc_DictKs_lTensor_inj
import Theorems.hex_1a.hex_c6.Thm_GlobalTheory_Cyc_DictKs_t2Space_locLat_V
import Theorems.hex_55.hex_ff.Thm_GlobalTheory_Cyc_DictKs_lTensor_TWmap
import Theorems.hex_cc.hex_8a.Thm_GlobalTheory_Cyc_DictKs_lTensor_TWact
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.DictKs
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable {W : LocWach PD LL O v n} {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
namespace GlobalTheory.Cyc.DictKs
theorem _root_.solution [T2Space LL] [IsTopologicalRing LL] (E : EtTie W RA RW inclR φR gR πA)
    (hinj : Function.Injective (algebraMap O RW))
    (hdense : ∀ M : Submonoid ↥W.GKs, IsClosed (M : Set ↥W.GKs) →
      (∀ g : ↥W.GKs, W.resΓ (g : G) = 1 → g ∈ M) → (∀ g : ↥W.GKs, W.resΓ (g : G) = W.gam → g ∈ M) →
      ∀ g, g ∈ M)
    (T Yt Z : LocLat G Qp LL O) (ι : LatHom T.L Yt.L) (π : LatHom Yt.L Z.L)
    (hS : IsSESLat (Qp := Qp) ι π) (yt : ↥Yt.L.T) (z : ↥Z.L.T) (e : W.DD Yt)
    (hz : (z : Z.V) = π.f yt) (he : E.jD Z (W.map π e) = (1 : RW) ⊗ₜ[O] z)
    (pr : ↥(W.divisibleCocycles T)) (h1 : W.map ι (pr : W.DD T × W.DD T).1 = W.φD Yt e - e)
    (h2 : W.map ι (pr : W.DD T × W.DD T).2 = W.γ Yt e - e)
    (c : ↥(latticeCocycles (resLat T W.GKs)))
    (hc : ∀ g : ↥W.GKs, ι.f ((c : ↥W.GKs → T.V) g) = Yt.ρ (g : G) yt - yt) :
    W.cl T pr = Submodule.Quotient.mk c := by
  have hjι : ∀ x, E.jD Yt (W.map ι x) = (onT ι).lTensor RW (E.jD T x) := fun x => E.jD_map ι x
  have hjπ : ∀ x, E.jD Z (W.map π x) = (onT π).lTensor RW (E.jD Yt x) := fun x => E.jD_map π x
  have hex := lTensor_exact RW (onT_exact hS) (onT_surj hS)
  have hzz : onT π yt = z := Subtype.ext hz.symm
  obtain ⟨b, hb⟩ := (hex (E.jD Yt e - (1 : RW) ⊗ₜ[O] yt)).1 (by
    rw [map_sub, ← hjπ, he, LinearMap.lTensor_tmul, hzz, sub_self])
  have hI := lTensor_inj hS RW
  have hφ : TWmap φR T b - b = E.jD T (pr : W.DD T × W.DD T).1 := by
    apply hI
    rw [map_sub, lTensor_TWmap, hb, ← hjι, h1, map_sub, map_sub, E.jD_φ]
    simp [TWmap]
  obtain ⟨c', hc', hval⟩ := E.cl_def T pr b hφ
  rw [← hc']
  congr 1
  haveI := Yt.L.free
  haveI := t2Space_locLat_V T
  have hone : Function.Injective fun y : ↥Yt.L.T => (1 : RW) ⊗ₜ[O] y := by
    have := Module.Flat.rTensor_preserves_injective_linearMap (M := ↥Yt.L.T)
      (Algebra.linearMap O RW) hinj
    intro a a' haa
    have h' : (1 : O) ⊗ₜ[O] a = (1 : O) ⊗ₜ[O] a' := this (by simpa using haa)
    simpa using congrArg (TensorProduct.lid O _) h'
  have hact : ∀ g : G, (onT ι).lTensor RW (TWact (gR g) T g b - b) =
      E.jD Yt (W.γD Yt (W.resΓ g) e - e) - (1 : RW) ⊗ₜ[O] (Yt.actT g yt - yt) := by
    intro g
    rw [map_sub, lTensor_TWact, hb, map_sub, map_sub, E.jD_act, tmul_sub]
    simp only [TWact, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_one]
    abel
  have key : ∀ (g : ↥W.GKs) (t : ↥T.L.T), (t : T.V) = (c' : ↥W.GKs → T.V) g →
      (onT ι).lTensor RW ((1 : RW) ⊗ₜ[O] t) = (1 : RW) ⊗ₜ[O] (Yt.actT g yt - yt) →
      (c' : ↥W.GKs → T.V) g = (c : ↥W.GKs → T.V) g := by
    intro g t ht h
    rw [LinearMap.lTensor_tmul] at h
    have h' := congrArg Subtype.val (hone h)
    apply hS.1
    rw [hc, ← ht]
    exact h'
  let M : Submonoid ↥W.GKs :=
    { carrier := {g | (c' : ↥W.GKs → T.V) g = (c : ↥W.GKs → T.V) g}
      mul_mem' := fun {a a'} ha ha' => by
        simp only [Set.mem_setOf_eq] at ha ha' ⊢
        rw [c'.2.1.2, c.2.1.2, ha, ha']
      one_mem' := by
        have e1 := c'.2.1.2 1 1
        have e2 := c.2.1.2 1 1
        simp only [mul_one, map_one, Module.End.one_apply, left_eq_add] at e1 e2
        simp only [Set.mem_setOf_eq]
        rw [e1, e2] }
  have hM := hdense M (isClosed_eq c'.2.1.1 c.2.1.1)
    (fun g hg => by
      let t : ↥T.L.T := ⟨(c' : ↥W.GKs → T.V) g, c'.2.2 g (Set.mem_univ _)⟩
      refine key g t rfl ?_
      rw [(hval g t rfl).1 hg, map_neg, hact, hg, W.γD_one]
      simp)
    (fun g hg => by
      let t : ↥T.L.T := ⟨(c' : ↥W.GKs → T.V) g, c'.2.2 g (Set.mem_univ _)⟩
      refine key g t rfl ?_
      rw [(hval g t rfl).2 hg, map_sub, hact, hg, ← hjι, h2]
      simp [LocWach.γ])
  exact Subtype.ext (funext fun g => hM g)
end GlobalTheory.Cyc.DictKs
