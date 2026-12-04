-- Prove2me | solution 1 for GlobalTheory.PreUnifLocal.exists_preU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:00:22.857036+00:00
-- url     : https://prove2.me/submissions/dc2d950d-0585-4510-bb6d-6196502ff69e

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_b5.hex_70.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsGenPullTriv
import Definitions.hex_11.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MorAlgSt
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ToATotal
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_e9.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsCPMapCompCancel
import Definitions.hex_02.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EvenCubicUnitEqOne
import Definitions.hex_5a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfSection
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_71.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGtCoordOfTorusQuotient
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_27.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyFormalUniformisationTowerStatement
import Definitions.hex_44.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyAlgebraisationFormalTowerAmpleStatement
import Definitions.hex_a5.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdditiveWeightPointsOfTorusTowerStatement
import Definitions.hex_9f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CubicalBundleRelAmpleOfAmpleFibresStatement
import Definitions.hex_b4.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KTrivOfClosedFibreLocalRingStatement
import Definitions.hex_88.hex_86.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordinatesCompatOfTorusCompatStatement
import Definitions.hex_3f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPreUOfFibres
import Theorems.hex_e7.hex_40.Thm_GlobalTheory_PreUnifLocal_exists_isQuotIso
import Theorems.hex_d5.hex_d5.Thm_GlobalTheory_PreUnifLocal_IsQuotIso_isGen
import Theorems.hex_fc.hex_ec.Thm_GlobalTheory_PreUnifLocal_gw_compat
import Theorems.hex_2e.hex_73.Thm_GlobalTheory_PreUnifLocal_IsQuotIso_vals
import Theorems.hex_42.hex_26.Thm_GlobalTheory_PreUnifLocal_sym_of_cp
import Theorems.hex_94.hex_42.Thm_GlobalTheory_PreUnifLocal_isLocalRing_quot
import Theorems.hex_d1.hex_5c.Thm_GlobalTheory_PreUnifLocal_isGrpPullback_thickMap
import Theorems.hex_42.hex_ed.Thm_GlobalTheory_AbelianDim_connectedSpace_spec_of_isLocalRing
import Theorems.hex_55.hex_bf.Thm_GlobalTheory_AbelianDim_exists_relDim
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_62.hex_04.Thm_GlobalTheory_FormalTower_isGrpPullback_thickMap
import Theorems.hex_a8.hex_f1.Thm_GlobalTheory_FormalTower_isLocalRing_quot
import Theorems.hex_1f.hex_c0.Thm_GlobalTheory_GroupConn_connectedSpace_group
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_d7.hex_ce.Thm_GlobalTheory_PairingLevels_Rep_rigid
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_72.hex_b2.Thm_GlobalTheory_UU_IsCPMap_exists_comp
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_2e.hex_01.Thm_GlobalTheory_WeightPoint_isGrpPullback_thickMap
import Theorems.hex_ca.hex_38.Thm_GlobalTheory_exists_gtCoord_of_torusQuotient
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_9b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_local
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.PreUnifLocal
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] {P : CP G} {X : Type} [AddCommGroup X]
namespace GlobalTheory.PreUnifLocal
theorem _root_.solution (hG : GlobalFnsSt)
    (hc : ∀ (D : DegPre R) (e : ℕ) (g : GtCoord I D e G) (g' : GtCoord I D (e + 1) G),
      thickMap R I e G ≫ g'.pG.left = g.pG.left → TorusCompat (thickTrans R I e) (thickMap R I e G) g.i g'.i →
      ∀ χ, LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ (g'.t χ) (thickMap R I e G)) (g.t χ))
    (hI : I ≠ ⊤) (hs : IsSemiAbelian G) [Module.Free ℤ X] [Module.Finite ℤ X] (T : TowerR I P X) (a : T.Alg)
    (hK : KTriv a.B a.M.L.L) (c : X → (𝟙_ _ ⟶ a.B)) (hadd : ∀ χ χ', c (χ + χ') = c χ * c χ')
    (hw : ∀ χ e, a.RepWt (c χ) χ e) (A : PolAV (Sp (FractionRing R))) (gen : (Over.pullback (jK R)).obj G ≅ A.A)
    (hgen : IsMonHom gen.hom) (hA : LBIso (A.L.pull gen.hom.left) (P.L.L.pull (pullback.fst G.hom (jK R)))) :
    ∃ (D : DegPre R) (U : PreU I D A G), U.P = P ∧ U.gen = gen := by
  obtain ⟨g, hg⟩ := GlobalTheory.AbelianDim.exists_relDim R a.B a.isAb
  obtain ⟨wA, hwA⟩ := hA
  choose psi hpsi using fun χ : X => DVR.exists_gen_of_local (V := FractionRing R) a.M.L.L a.M.L.isLB (K := PUnit)
    (fun _ => ptK (c χ)) (fun _ => -1)
  let B : PolAV (Spec (CommRingCat.of R)) :=
    { A := a.B, isAb := a.isAb, g := g, smoothDim := hg, L := a.M.L.L, isLB := a.M.L.isLB,
      rigid := ⟨a.M.L.rig, a.M.L.rigGen⟩, sym := sym_of_cp a.M, ample := a.ample, ktriv := hK }
  let D : DegPre R :=
    { P := B, rig := a.M.L.rig, rig_gen := a.M.L.rigGen, cub := a.M.c, sym := a.M.sym, sym_gen := a.M.sym_gen,
      sym_rig := a.M.sym_rig, X := X, c := c, c_add := hadd, psi := psi, psi_gen := hpsi }
  choose gt hi hp using fun e => GlobalTheory.exists_gtCoord_of_torusQuotient hG R I D e G (T.l e).Q (a.b e)
    (a.b_pb e).1 (fun χ => hw χ e)
  have hq : ∀ e, thickMap R I e G ≫ (gt (e + 1)).pG.left = (gt e).pG.left := fun e => by
    rw [hp, hp, ← Category.assoc, ← T.β_q, Category.assoc, a.b_β]
  choose u hu using fun e => (T.l e).lev
  have hv : ∀ e, ∃ v, IsCPMap (T.l e).Pe a.M (thick R I e) (gt e).pG.left (Over.w (gt e).pG) v := fun e => by
    obtain ⟨h, v, hv⟩ := a.b_pb e
    have : ∀ f p (_ : f = 𝟙 _ ≫ thick R I e) (_ : p = (T.l e).Q.q.left ≫ a.b e) hw,
        ∃ v, IsCPMap (T.l e).Pe a.M f p hw v := by
      rintro _ _ rfl rfl hw
      obtain ⟨v', -, h'⟩ := hv.exists_comp (T.l e).D.map hw
      exact ⟨v', h'⟩
    exact this _ _ (Category.id_comp _).symm (hp e) _
  choose v hv using hv
  choose w hw using fun e => exists_isQuotIso (T.l e).Pe.L.isLB P.L.isLB a.M.L.isLB ((isGen_iff _).1 (hu e).gen)
    ((isGen_iff _).1 (hv e).gen)
  refine ⟨D,
    { semi := hs, gen := gen, gen_hom := hgen, P := P, wA := wA, wA_gen := hwA, gt := gt, gt_q := hq
      gt_t := fun e => hc D e _ _ (hq e) (by rw [hi, hi]; exact T.tor e)
      w := w
      w_gen := fun e => (hw e).isGen (T.l e).Pe.L.isLB ((isGen_iff _).1 (hu e).gen) ((isGen_iff _).1 (hv e).gen)
      w_vals := fun e Z z JG J hJG hJ W hW => ?_
      w_compat := fun e Z x z j k hj hk => ?_ }, rfl, rfl⟩
  · exact IsQuotIso.vals (fstG I e G) (gt e).pG (hu e) (hv e) (hw e) Z z JG J hJG hJ W hW
  · have := isLocalRing_quot hI e
    have := GlobalTheory.AbelianDim.connectedSpace_spec_of_isLocalRing (R ⧸ I ^ (e + 1))
    have hs' := Geo.Tor.IsSemiAbelian.pullback (thick R I e) G hs
    have := hs'.smooth
    have := hs'.geomConnected
    have : ConnectedSpace (thickObj R I e G).left := (GlobalTheory.GroupConn.connectedSpace_group _ (thickObj R I e G)).1
    exact gw_compat hG (T.l e).Q (thickTrans_comp R I e) ((pullback.lift_fst _ _ _).trans (Category.comp_id _)) (hq e)
      (isGrpPullback_thickMap e) (hu e) (hu (e + 1)) (hv e) (hv (e + 1)) (hw e) (hw (e + 1)) Z x z j k hj hk
end GlobalTheory.PreUnifLocal
