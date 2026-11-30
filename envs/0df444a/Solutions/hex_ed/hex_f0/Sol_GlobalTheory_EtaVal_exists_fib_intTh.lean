-- Prove2me | solution 1 for GlobalTheory.EtaVal.exists_fib_intTh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:47:00.995138+00:00
-- url     : https://prove2.me/submissions/736b7058-528d-468a-bde4-6e7296cac854

import Mathlib
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_ExistsSecTie
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_9a.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_DataAtPointN3
import Definitions.hex_0d.hex_b6.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiesOverBaseChange
import Definitions.hex_5d.hex_73.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPoint
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_8a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsFibIntTh
import Theorems.hex_80.hex_a4.Thm_GlobalTheory_EtaVal_FibEx_val_of_pmaps
import Theorems.hex_ef.hex_2e.Thm_GlobalTheory_EtaVal_FibEx_gs_isoMaps
import Theorems.hex_14.hex_10.Thm_GlobalTheory_EtaVal_FibEx_core
import Theorems.hex_d9.hex_10.Thm_GlobalTheory_EtaVal_FibEx_rigIso_pt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ef.hex_6f.Thm_GlobalTheory_ChartPush_gs_appLE
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
import Theorems.hex_a0.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pmaps_comp
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext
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
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EtaVal
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj GlobalTheory.EtaForm GlobalTheory.EtaVal
open Formalism.MainNotions.DIV.Cons (SCF intO)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open FibEx
namespace GlobalTheory.EtaVal
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V] [Algebra c.F (FractionRing V)] (y : FrPt Xo c (FractionRing V)) (G : SAB H (Sp V)) (_ : IntSec Xo V y.x y.s G) (P : PELUnif (maximalIdeal V) G), ∃ (Φ : Fib Xo y.x P.A) (w₀ : GlobalTheory.UT.W0 P.U.toUnifPre), GlobalTheory.UT.NormW P.U.toUnifPre w₀ Φ.ρ ∧ (∀ a : 𝓞 E, ((letI := H.starRing; P.oA.act a : P.A.A ⟶ P.A.A)).left ≫ Φ.φ = Φ.φ ≫ (Xo.univ.t.act.act a).left) ∧ ∀ (F : Type) [Field F] [Algebra (FractionRing V) F] [Algebra c.F F] (ψ : FractionRing V →ₐ[c.F] F) (z : FrPt Xo c F) (th : GlobalTheory.UT.SecA P.A F 1), ψ.toRingHom = algebraMap (FractionRing V) F → FrMap ψ y z → Φ.SecTie z.x z.s th → IntTh P.U.toUnifPre w₀ th := by
  intro E _ _ _ H Dw l Xo c V _ _ _ _ y G I P
  obtain ⟨g₁, r₁⟩ := rigIso_pt I.rig1
  obtain ⟨g₂, r₂⟩ := rigIso_pt I.rig2
  have hL := Xo.univ.t.PP.isLB
  have hL' := I.t'.PP.isLB
  obtain ⟨κ, hκ, eκ, w', ρ, w₀, g', hρ, hN, hI⟩ := core P.U.toUnifPre G.PP P.bundle I.t'.PP I.m2.cart I.w2 g₂ r₂ I.θ I.σ
    (fun Z r z j k hj hk => by
      have le : (G.PP.L.pull I.m2.φ).U (fun _ => j) ≤ I.m2.φ ⁻¹ᵁ G.PP.L.U j := fun q hq => mem_pull.1 hq
      refine Eq.trans ?_ (gs_isoMaps I.maps2 Z r z j k hj hk)
      rw [I.pull (fun _ => j) le]
      exact (gs_appLE I.m2.φ _ _ le r z (mem_pull.2 hj) _).symm)
  obtain ⟨ω, Tr⟩ := exists_comp hL' I.w1 w' g₁ g' hL P.A.isLB
  have cart : IsGrpPullback P.A.A Xo.univ.t.G y.x (κ.hom.left ≫ I.m1.φ) :=
    ((isGrpPullback_of_iso κ).comp I.m1.cart).congr (Category.id_comp _) rfl
  have e₁ : eSec P.A.A ≫ κ.hom.left = 𝟙 _ ≫ eSec I.t'.G := (cubeMapOf (isGrpPullback_of_iso κ)).e_comm
  have hω := Tr.pmaps_comp hL' (fun _ => e₁) r₁ hρ
  rw [Category.id_comp] at hω
  refine ⟨⟨κ.hom.left ≫ I.m1.φ, cart, ω, (isGen_iff ω).2 (Tr.pgen_comp hL' g₁ g'), ρ, hN.2.1,
    fun z JA J hA hJ => val_of_pmaps (cubeMapOf cart).e_comm hω z hA hJ⟩, w₀, hN, fun a => ?_,
    fun F _ _ _ ψ z th hψ hm hT => hI F th fun Z r p JA i hA hi => ?_⟩
  · let _ := H.starRing
    have x₁ : P.oA.act a ≫ P.U.gen.inv = P.U.gen.inv ≫ (Over.pullback (jK V)).map (G.act.act a) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (P.lin.ext a).symm
    have x₂ : ((Over.pullback (jK V)).map (G.act.act a)).left ≫ pullback.fst G.G.hom (jK V) =
        pullback.fst G.G.hom (jK V) ≫ (G.act.act a).left := pullback.lift_fst _ _ _
    have x₃ : (P.oA.act a).left ≫ κ.hom.left = κ.hom.left ≫ (I.t'.act.act a).left := by
      apply I.m2.cart.1.hom_ext
      · rw [Category.assoc, Category.assoc, I.m2.act, ← Category.assoc κ.hom.left, eκ, ← Category.assoc,
          ← Over.comp_left, x₁, Over.comp_left, Category.assoc, x₂, Category.assoc]
      · simp only [Category.assoc, Over.w]
    show (P.oA.act a).left ≫ κ.hom.left ≫ I.m1.φ = (κ.hom.left ≫ I.m1.φ) ≫ _
    rw [← Category.assoc, x₃, Category.assoc, I.m1.act, Category.assoc]
  · obtain ⟨hx, -, pm, pm₁, pm₂, hpm⟩ := hm
    let a0 : Over.mk (I.t'.G.hom ≫ y.x) ⟶ Over.mk y.x := Over.homMk I.t'.G.hom rfl
    let b0 : Over.mk (I.t'.G.hom ≫ y.x) ⟶ Xo.univ.t.G := Over.homMk I.m1.φ I.m1.cart.1.w
    let g : I.t'.G.left ⟶ Gx y.x := (lift a0 b0).left
    have gf : g ≫ (fst (Over.mk y.x) Xo.univ.t.G).left = I.t'.G.hom := congrArg (fun q => q.left) (lift_fst a0 b0)
    have gs' : g ≫ (snd (Over.mk y.x) Xo.univ.t.G).left = I.m1.φ := congrArg (fun q => q.left) (lift_snd a0 b0)
    clear_value g
    let p₁ : (TFK (R := V) F ⊗ P.A.A).left ⟶ Sp F := (fst (TFK (R := V) F) P.A.A).left
    let a : Z ⟶ P.A.A.left := r ≫ (snd (TFK (R := V) F) P.A.A).left
    have hj : spMap ψ.toRingHom = jFK (R := V) F := by rw [hψ]
    have a2 : (r ≫ p₁) ≫ spMap ψ.toRingHom = a ≫ P.A.A.hom := by
      rw [hj, Category.assoc, Category.assoc]
      exact congrArg (r ≫ ·) ((Over.w (fst (TFK (R := V) F) P.A.A)).trans (Over.w (snd (TFK (R := V) F) P.A.A)).symm)
    have w : (r ≫ p₁) ≫ z.x = (a ≫ κ.hom.left ≫ I.m1.φ) ≫ Xo.univ.t.G.hom := by
      rw [hx, ← Category.assoc, a2, Category.assoc a, Category.assoc a, cart.1.w]
    let r' : Z ⟶ Gx z.x := pullback.lift (r ≫ p₁) (a ≫ κ.hom.left ≫ I.m1.φ) w
    have h1 : r' ≫ (fst (Over.mk z.x) Xo.univ.t.G).left = r ≫ p₁ := pullback.lift_fst _ _ _
    have h2 : r' ≫ (snd (Over.mk z.x) Xo.univ.t.G).left = a ≫ κ.hom.left ≫ I.m1.φ := pullback.lift_snd _ _ _
    clear_value r'
    have e : r' ≫ pm = (a ≫ κ.hom.left) ≫ g := by
      apply pullback.hom_ext
      · show (r' ≫ pm) ≫ (fst (Over.mk y.x) Xo.univ.t.G).left = (_ ≫ g) ≫ (fst (Over.mk y.x) Xo.univ.t.G).left
        rw [Category.assoc, pm₂, ← Category.assoc, h1, Category.assoc _ g, gf, Category.assoc a, Over.w]
        exact a2
      · show (r' ≫ pm) ≫ (snd (Over.mk y.x) Xo.univ.t.G).left = (_ ≫ g) ≫ (snd (Over.mk y.x) Xo.univ.t.G).left
        rw [Category.assoc, pm₁, Category.assoc _ g, gs']
        exact h2.trans (Category.assoc _ _ _).symm
    obtain ⟨J, hJ, -⟩ := exists_good Xo.univ.t.PP.L hL p (K := PEmpty) PEmpty.elim PEmpty.elim (fun a => a.elim)
      (fun a => a.elim)
    have k := hT.2 Z r r' (h2.trans (Category.assoc _ _ _)) h1 p JA J hA hJ
    have mz := hJ.mem (fun _ : Fin 1 => (snd (Over.mk z.x) Xo.univ.t.G).left) r'
    have mj : I.m1.φ (κ.hom.left (a p)) ∈ Xo.univ.t.PP.L.U (J (r' ≫ (snd (Over.mk z.x) Xo.univ.t.G).left)) := by
      rw [h2]; exact hJ (a ≫ κ.hom.left ≫ I.m1.φ)
    unfold sval at k
    beta_reduce at k
    generalize J (r' ≫ (snd (Over.mk z.x) Xo.univ.t.G).left) = j at k mz mj
    have le₁ : (PPx z.x).U (fun _ => j) ≤ pm ⁻¹ᵁ (PPx y.x).U (fun _ => j) := fun q hq =>
      Set.mem_iInter.2 fun _ => (congrArg (fun u => u q ∈ Xo.univ.t.PP.L.U j) pm₁).mpr (Set.mem_iInter.1 hq 0)
    have le₂ : (Xo.univ.t.PP.L.pull I.m1.φ).U (fun _ => j) ≤ g ⁻¹ᵁ (PPx y.x).U (fun _ => j) := fun q hq =>
      Set.mem_iInter.2 fun _ => (congrArg (fun u => u q ∈ Xo.univ.t.PP.L.U j) gs').mpr (mem_pull.1 hq)
    have k₁ : gs r' p ((PPx z.x).U (fun _ => j)) (z.s.f (fun _ => j)) =
        gs (r' ≫ pm) p ((PPx y.x).U (fun _ => j)) (y.s.f (fun _ => j)) :=
      (congrArg (gs r' p _) (hpm (fun _ => j) le₁).symm).trans (gs_appLE pm _ _ le₁ r' p mz _)
    have k₂ : gs (a ≫ κ.hom.left) p _ (I.s1.f (fun _ => j)) =
        gs ((a ≫ κ.hom.left) ≫ g) p ((PPx y.x).U (fun _ => j)) (y.s.f (fun _ => j)) :=
      (congrArg (gs (a ≫ κ.hom.left) p _) (I.gen1 g gs' gf (fun _ => j) le₂)).trans
        (gs_appLE g _ _ le₂ (a ≫ κ.hom.left) p (mem_pull.2 mj) _)
    have k₃ := gs_isoMaps I.maps1 Z (a ≫ κ.hom.left) p j i mj hi
    have k₄ := Tr Z a p j i (JA a) mj hi (hA a)
    rw [e, ← k₂, k₃] at k₁
    have k₅ := k₁.symm.trans (k.trans (congrArg (fun u => u.val * GlobalTheory.UT.sA th r p JA) k₄))
    rw [Units.val_mul, _root_.mul_assoc] at k₅
    exact (Units.mul_right_inj _).1 k₅
end GlobalTheory.EtaVal
