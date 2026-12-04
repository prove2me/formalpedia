-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgePull.value_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:14:20.410779+00:00
-- url     : https://prove2.me/submissions/cc766b16-5aaf-4865-8c03-26a500bba116

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Definitions.hex_04.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorFlag
import Definitions.hex_9f.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompat
import Definitions.hex_a2.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductOnSpan
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_c8.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductPullbackUniqueStatement
import Definitions.hex_3f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFiniteExtension
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_da.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_LieCarrier_genMap_fromSpecStalk
import Theorems.hex_c3.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_dualMap_comp
import Theorems.hex_5a.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_ext_up
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_RegAtDom_genMap_stalkMap
import Theorems.hex_2e.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_lieLat_carrier
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a2.hex_f2.Thm_GlobalTheory_SqZero_dualMap_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgePull
open scoped ComplexOrder Matrix
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω'] {ξ : Sp Ω ⟶ X} {ξ' : Sp Ω' ⟶ X'} {f : X' ⟶ X}
  {i : Ω →+* Ω'} {G : Over X} {G' : Over X'} [GrpObj G] [IsCommMonObj G] [GrpObj G'] {φ : G'.left ⟶ G.left}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω' V']
  {M : LieModel G ξ V} {M' : LieModel G' ξ' V'} {j : V →+ V'}
namespace GlobalTheory.CompanionTheory.Ar.HodgePull
theorem _root_.solution (hd : GlobalTheory.CompanionTheory.Ar.Dominates ξ' ξ f i) (hG : IsGrpPullback G' G f φ)
    (hj : ∀ e, (M'.pt (j e)).left ≫ φ = Spec.map (CommRingCat.ofHom (dualMap i)) ≫ (M.pt e).left)
    {z : Sp ℂ ⟶ X'} (hq : genPt ξ' ⤳ centre z) (hp : genPt ξ ⤳ f (centre z)) {e : V}
    (he : e ∈ M.lat ⟨f (centre z), hp⟩) :
    ∃ (w : epsAt (z ≫ f) ⟶ G) (w' : epsAt z ⟶ G'), M.ValAt (z ≫ f) e w ∧ M'.ValAt z (j e) w' ∧
      w'.left ≫ φ = w.left := by
  obtain ⟨v, hv⟩ := ((lieLat_carrier X G Ω ξ V M _).1 e).1 he
  have hx' := LieCarrier.genMap_fromSpecStalk (ξ := ξ') ⟨centre z, hq⟩
  have hρ := Scheme.SpecMap_stalkMap_fromSpecStalk f (x := centre z)
  have hρ' : (genMap ξ' ⟨centre z, hq⟩).comp (f.stalkMap (centre z)).hom = i.comp (genMap ξ ⟨f (centre z), hp⟩) :=
    RingHom.ext (RegAtDom.genMap_stalkMap hd _ hq hp)
  obtain ⟨v', hv', hφ⟩ := LiePull.ext_up (ρ := (f.stalkMap (centre z)).hom) (g := genMap ξ ⟨f (centre z), hp⟩)
    (g' := genMap ξ' ⟨centre z, hq⟩) (x := X.fromSpecStalk (f (centre z))) (x' := X'.fromSpecStalk (centre z))
    (M := M) (M' := M') hG hj hρ hρ' hx' (v := v) hv
  have hc₁ : Spec.map (CommRingCat.ofHom (Scheme.stalkClosedPointTo z).hom) ≫ X'.fromSpecStalk (centre z) = z :=
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk z
  have hc₀ : Spec.map (CommRingCat.ofHom (Scheme.stalkClosedPointTo (z ≫ f)).hom) ≫ X.fromSpecStalk (f (centre z)) =
      z ≫ f := Scheme.Spec_stalkClosedPointTo_fromSpecStalk (z ≫ f)
  refine ⟨LieCarrier.epsHom _ _ _ hc₀ ≫ v, LieCarrier.epsHom _ _ _ hc₁ ≫ v', ⟨hp, v, hv, rfl⟩, ⟨hq, v', hv', rfl⟩, ?_⟩
  have e0 : (Scheme.stalkClosedPointTo (z ≫ f)).hom =
      (Scheme.stalkClosedPointTo z).hom.comp (f.stalkMap (centre z)).hom :=
    congrArg (fun t => t.hom) (Scheme.stalkClosedPointTo_comp z f)
  show (Spec.map (CommRingCat.ofHom (dualMap (Scheme.stalkClosedPointTo z).hom)) ≫ v'.left) ≫ φ =
    Spec.map (CommRingCat.ofHom (dualMap (Scheme.stalkClosedPointTo (z ≫ f)).hom)) ≫ v.left
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun t => Spec.map (CommRingCat.ofHom (dualMap (Scheme.stalkClosedPointTo z).hom)) ≫ t) hφ).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine congrArg (fun t => t ≫ v.left) ?_
  have e1 : dualMap (Scheme.stalkClosedPointTo (z ≫ f)).hom =
      (dualMap (Scheme.stalkClosedPointTo z).hom).comp (dualMap (f.stalkMap (centre z)).hom) := by
    rw [e0]
    exact (LiePull.dualMap_comp _ _).symm
  have e2 := congrArg (fun t => Spec.map (CommRingCat.ofHom t)) e1
  exact Eq.trans (Spec.map_comp (CommRingCat.ofHom _) (CommRingCat.ofHom _)).symm e2.symm
end GlobalTheory.CompanionTheory.Ar.HodgePull
