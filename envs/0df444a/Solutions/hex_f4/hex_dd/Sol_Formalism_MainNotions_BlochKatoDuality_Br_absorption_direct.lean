-- Prove2me | solution 1 for Formalism.MainNotions.BlochKatoDuality.Br.absorption_direct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:42:34.145791+00:00
-- url     : https://prove2.me/submissions/0769b22d-6cb9-49e4-bcfe-5dbf02f25d17

import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Theorems.hex_19.hex_ce.Thm_Formalism_MainNotions_BlochKatoDuality_Br_exists_lin_lift
import Theorems.hex_82.hex_6b.Thm_Formalism_MainNotions_BlochKatoDuality_Br_shear_lattice
import Theorems.hex_33.hex_a0.Thm_Formalism_MainNotions_BlochKatoDuality_Br_shear_stable
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_36.hex_1e.Thm_Formalism_WeaklyAdmissibleFiltrations_cocyclesFunctorial_holds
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
open Formalism Formalism.MainNotions Formalism.MainNotions.BlochKatoDuality
open Formalism.MainNotions.BlochKatoDuality.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL]
namespace Formalism.MainNotions.BlochKatoDuality.Br
theorem _root_.solution {X U : GRep G Qp LL O} (LT : Lattice (O := O) U.ρ) (e : ℕ)
    (hL : LiftAll PD X U e) (LY : Lattice (O := O) X.ρ) (φ : ↥LY.T →ₗ[O] (U.V ⧸ LT.T))
    (hφ : IsGMapD LY LT φ) (y : ↥(latticeCocycles LY)) (hy : (y : G → X.V) ∈ latticeFiniteCocycles PD LY) :
    ((PD.p : O) ^ e) • pushD LY LT φ y ∈ HfD PD LT := by
  obtain ⟨ψ, hψ⟩ := exists_lin_lift LY.T LY.fg LY.span LT.T φ
  have hst := shear_stable LT LY φ hφ ψ hψ
  obtain ⟨hfg, hsp⟩ := shear_lattice LY.T LY.fg LY.span LT.T LT.fg LT.span ψ
  let L : Lattice (O := O) (prodRep X U).ρ :=
    mkLat (A := prodRep X U) (shear LY.T LT.T ψ) hst hfg hsp
  let F : LatHom L LY :=
    { f := LinearMap.fst LL X.V U.V
      equiv := fun g x => rfl
      cont := continuous_fst
      T_le := fun x hx => hx.1 }
  have hon : F.Onto := fun v hv => ⟨(v, ψ v), ⟨hv, by simp⟩, rfl⟩
  have hs1 : IsSubSumOf (prodRep X U).ρ X.ρ U.ρ :=
    ⟨1, 1, fun _ => LinearMap.fst LL X.V U.V, fun _ => LinearMap.snd LL X.V U.V,
      fun _ _ _ => rfl, fun _ _ _ => rfl, fun w h1 h2 => Prod.ext (h1 0) (h2 0)⟩
  have hs2 : IsSubSumOf X.ρ X.ρ U.ρ :=
    ⟨1, 0, fun _ => LinearMap.id, fun _ => 0, fun _ _ _ => rfl, fun j => j.elim0,
      fun w h1 _ => h1 0⟩
  have hlift := hL (prodRep X U) X hs1 hs2 L LY F hon (y : G → X.V) hy
  obtain ⟨a, ⟨yt, hyt, rfl⟩, b, ⟨t, ht, rfl⟩, hab⟩ := Submodule.mem_sup.1 hlift
  have hsnd : (LinearMap.snd LL X.V U.V) ∘ yt ∈ finiteCocycles PD U.ρ :=
    (cocyclesFunctorial_holds G Qp K₀ K B BdR PD LL (X.V × U.V) U.V (X.ρ.prod U.ρ) U.ρ
      (LinearMap.snd LL X.V U.V) continuous_snd (fun g x => rfl) yt).2 hyt.2
  have key : ((PD.p : O) ^ e) • pushD LY LT φ y =
      LinearMap.compLeft LT.T.mkQ G ((LinearMap.snd LL X.V U.V) ∘ yt) +
        (LinearMap.pi fun g => actD LT g - LinearMap.id) (φ ⟨t, ht⟩) := by
    funext g
    have hg : ((PD.p : O) ^ e) • (y : G → X.V) g = (yt g).1 + (X.ρ g t - t) :=
      (congrFun hab g).symm
    have hm : (yt g).2 - ψ (yt g).1 ∈ LT.T := (hyt.1.2 g (Set.mem_univ g)).2
    have e1 : (Submodule.Quotient.mk (ψ (yt g).1) : U.V ⧸ LT.T) =
        Submodule.Quotient.mk (yt g).2 :=
      ((Submodule.Quotient.eq _).2 hm).symm
    have e2 : (Submodule.Quotient.mk (ψ (X.ρ g t)) : U.V ⧸ LT.T) = actD LT g (φ ⟨t, ht⟩) := by
      have := hφ g ⟨t, ht⟩
      rw [hψ] at this
      exact this
    have e3 : (Submodule.Quotient.mk (ψ t) : U.V ⧸ LT.T) = φ ⟨t, ht⟩ := (hψ ⟨t, ht⟩).symm
    show ((PD.p : O) ^ e) • φ (evT LY g y) =
      Submodule.Quotient.mk (yt g).2 + (actD LT g (φ ⟨t, ht⟩) - φ ⟨t, ht⟩)
    rw [hψ, ← Submodule.Quotient.mk_smul, ← LinearMap.map_smul_of_tower]
    have hg' : ((PD.p : O) ^ e) • ((evT LY g y : ↥LY.T) : X.V) = (yt g).1 + (X.ρ g t - t) := hg
    rw [hg', map_add, map_sub, Submodule.Quotient.mk_add, Submodule.Quotient.mk_sub, e1, e2, e3]
  rw [key]
  exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hsnd) (LinearMap.mem_range_self _ _)
end Formalism.MainNotions.BlochKatoDuality.Br
