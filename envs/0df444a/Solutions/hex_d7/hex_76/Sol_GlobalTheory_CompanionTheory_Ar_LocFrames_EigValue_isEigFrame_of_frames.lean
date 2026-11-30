-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFrames.EigValue.isEigFrame_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:40:49.778927+00:00
-- url     : https://prove2.me/submissions/f1c0e8a7-4d45-4a23-b338-f6b3c2c60ef2

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_14.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundle
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelEigenvectorsActionStatement
import Definitions.hex_bc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStableEigenTangentsStatement
import Definitions.hex_36.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEigenAtComponentStalkStatement
import Definitions.hex_8f.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentComplexPointTangents
import Theorems.hex_92.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_LocFrames_EigValue_frame_change
import Theorems.hex_81.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_one
import Theorems.hex_6a.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_LieCarrier_tan_ext
import Theorems.hex_74.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_exists_tr
import Theorems.hex_66.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_pt_left_inj
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_4e.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_tan_ext
import Theorems.hex_a9.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_exists_tr
import Theorems.hex_a1.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_pt_left_inj
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_4c.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists_unique_act
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_94.hex_5a.Thm_GlobalTheory_T_lie_model_eigenvectors_action
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_71.hex_30.Thm_PositivityTheory_Xgf_lie_model_eigenvectors_action
import Theorems.hex_cd.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tan_ext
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFrames GlobalTheory.CompanionTheory.Ar.LocFrames.EigValue
open GlobalTheory.CompanionTheory.Ar.LieTangent GlobalTheory.CompanionTheory.Ar.LieVB
namespace GlobalTheory.CompanionTheory.Ar.LocFrames.EigValue
theorem _root_.solution {X : Scheme.{0}} {G : Over X} [GrpObj G] [IsCommMonObj G] {Ω : Type} [Field Ω]
    {ξ : Sp Ω ⟶ X} {V : Type} [AddCommGroup V] [Module Ω V] (M : LieModel G ξ V) (p : Cpt ξ)
    (hinj : Function.Injective (genMap ξ p)) {T : Type} [CommRing T] (θ : X.presheaf.stalk p.1 →+* T) (y : Sp T ⟶ X)
    (hy : spMap θ ≫ X.fromSpecStalk p.1 = y) {Oe : Type} [CommRing Oe] (act : OAct Oe G) (τ : Oe →+* T) {r n : ℕ}
    (e : Fin r → (epsAt (X.fromSpecStalk p.1) ⟶ G)) (e' : Fin n → (epsAt (X.fromSpecStalk p.1) ⟶ G))
    (b : Fin r → V) (v : Fin n → V) (w : Fin n → (epsAt y ⟶ G))
    (hb : ∀ k, M.Extends p (b k) (e k)) (hv : ∀ i, M.Extends p (v i) (e' i))
    (hw : ∀ i, (w i).left = spMap (dualMap θ) ≫ (e' i).left)
    (hbl : LinearIndependent Ω b) (hvl : LinearIndependent Ω v)
    (hs : Submodule.span (regAt ξ p) (Set.range b) = Submodule.span (regAt ξ p) (Set.range v))
    (hu : ∀ u : Fin r → (epsAt y ⟶ G), (∀ k, (u k).left = spMap (dualMap θ) ≫ (e k).left) → IsEigFrame act y τ u) :
    IsEigFrame act y τ w := by
  obtain ⟨F, _, _, ⟨MA⟩⟩ := lieModel_exists X G (X.presheaf.stalk p.1) (X.fromSpecStalk p.1)
  obtain ⟨N, _, _, ⟨My⟩⟩ := lieModel_exists X G T y
  obtain ⟨ρ, hρ, -⟩ := lieModel_exists_unique_act X G T y N My Oe act.act act.hom act.one act.mul act.add
  obtain ⟨j, hj⟩ := exists_tr (A := X.presheaf.stalk p.1) (X.fromSpecStalk p.1) ξ (genMap ξ p) (spec_genMap ξ p) MA M
  obtain ⟨jy, hjy⟩ := exists_tr (A := X.presheaf.stalk p.1) (X.fromSpecStalk p.1) y θ hy MA My
  choose f hf using fun k => MA.onto (e k) (hb k).1
  choose g hg using fun i => MA.onto (e' i) (hv i).1
  have hji : Function.Injective j := fun a a' h => MA.inj (tan_ext hinj (MA.tan a) (MA.tan a') (by
    rw [← hj, ← hj, h]))
  have hjf : ∀ k, j (f k) = b k := fun k => pt_left_inj M (by rw [hj, hf]; exact (hb k).2.symm)
  have hjg : ∀ i, j (g i) = v i := fun i => pt_left_inj M (by rw [hj, hg]; exact (hv i).2.symm)
  have hfr := ((GlobalTheory.T.lie_model_eigenvectors_action X T G y N My).2 Oe act ρ τ hρ).2
  obtain ⟨hul, hus⟩ := (hfr r _).1 (hu (fun k => My.pt (jy (f k))) fun k => by rw [hjy, hf])
  have hfb : (fun k => j (f k)) = b := funext hjf
  have hgv : (fun i => j (g i)) = v := funext hjg
  obtain ⟨h1, h2⟩ := frame_change hinj j hji jy f g (by rw [hfb]; exact hbl) (by rw [hgv]; exact hvl)
    (by rw [hfb, hgv]; exact hs) hul
  have hwe : w = fun i => My.pt (jy (g i)) := funext fun i => Over.OverMorphism.ext (by
    rw [hjy, hg, hw])
  rw [hwe]
  exact (hfr n _).2 ⟨h1, h2.trans hus⟩
end GlobalTheory.CompanionTheory.Ar.LocFrames.EigValue
