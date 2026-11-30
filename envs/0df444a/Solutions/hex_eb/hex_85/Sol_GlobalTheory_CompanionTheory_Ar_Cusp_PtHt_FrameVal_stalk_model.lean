-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FrameVal.stalk_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:59:14.458867+00:00
-- url     : https://prove2.me/submissions/04cf4d9c-6c5c-4936-ac94-6d26e767d569

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_da.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValues
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_9c.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimesStatement
import Definitions.hex_31.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuesOfFrame
import Theorems.hex_91.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FrameVal_exists_model_of_eq
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_01.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_extends_iff
import Theorems.hex_b9.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_mem_lat_iff
import Theorems.hex_35.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_pt_smul
import Theorems.hex_23.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_base_scale
import Theorems.hex_79.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_isTanAt_base
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_49.hex_da.Thm_GlobalTheory_T_lie_model_finite_base_change
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FrameVal
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {G : Over X} [GrpObj G]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FrameVal
theorem _root_.solution [IsCommMonObj G] [Smooth G.hom] {Li : Type} [AddCommGroup Li] [Module Ω Li] (M : LieModel G ξ Li)
    (hξ : IsCptGen ξ) {L : Type} [Field L] (z : Sp L ⟶ X) (h : genPt ξ ⤳ centre z) {V : Type} [AddCommGroup V]
    [Module L V] (Mz : LieModel G z V) :
    ∃ (T : Type) (_ : AddCommGroup T) (_ : Module (X.presheaf.stalk (centre z)) T)
      (M0 : LieModel (R := X.presheaf.stalk (centre z)) G (X.fromSpecStalk (centre z)) T) (i : T →+ Li) (β : T →+ V),
      (∀ t, M.Extends ⟨centre z, h⟩ (i t) (M0.pt t)) ∧
      (∀ t, Mz.pt (β t) = LieTangent.epsBase _ (LieTangent.spec_centre z) ≫ M0.pt t) ∧
      (∀ (a : X.presheaf.stalk (centre z)) t, i (a • t) = genMap ξ ⟨centre z, h⟩ a • i t) ∧
      (∀ (a : X.presheaf.stalk (centre z)) t, β (a • t) = (Scheme.stalkClosedPointTo z).hom a • β t) ∧
      (∀ e ∈ M.lat ⟨centre z, h⟩, ∃ t, i t = e) ∧
      (∀ ψ : T →+ L, (∀ (a : X.presheaf.stalk (centre z)) t, ψ (a • t) = (Scheme.stalkClosedPointTo z).hom a * ψ t) →
        ∃ F : V →ₗ[L] L, ∀ t, F (β t) = ψ t) ∧
      ∀ P : Submodule L V, (∀ t, β t ∈ P) → P = ⊤ := by
  obtain ⟨T, iT, mT, ⟨M0⟩⟩ := lieModel_exists X G (X.presheaf.stalk (centre z)) (X.fromSpecStalk (centre z))
  let q : Cpt ξ := ⟨centre z, h⟩
  have exi : ∀ t, ∃ e, M.pt e = LieTangent.epsBase (genMap ξ q) (LieTangent.spec_genMap ξ q) ≫ M0.pt t := fun t =>
    M.onto _ (LieTangent.isTanAt_base _ _ (M0.tan t))
  choose fi hfi using exi
  have exb : ∀ t, ∃ x, Mz.pt x = LieTangent.epsBase _ (LieTangent.spec_centre z) ≫ M0.pt t := fun t =>
    Mz.onto _ (LieTangent.isTanAt_base _ _ (M0.tan t))
  choose fb hfb using exb
  let i : T →+ Li := AddMonoidHom.mk' fi fun a b => M.inj (by rw [M.add, hfi, hfi, hfi, M0.add, comp_mul])
  let β : T →+ V := AddMonoidHom.mk' fb fun a b => Mz.inj (by rw [Mz.add, hfb, hfb, hfb, M0.add, comp_mul])
  have hi : ∀ t, M.pt (i t) = LieTangent.epsBase (genMap ξ q) (LieTangent.spec_genMap ξ q) ≫ M0.pt t := hfi
  have hβ : ∀ t, Mz.pt (β t) = LieTangent.epsBase _ (LieTangent.spec_centre z) ≫ M0.pt t := hfb
  have hext : ∀ t, M.Extends q (i t) (M0.pt t) := fun t => (M.extends_iff _ _ _).2 ⟨M0.tan t, hi t⟩
  have hsi : ∀ (a : X.presheaf.stalk (centre z)) t, i (a • t) = genMap ξ q a • i t := fun a t => M.inj (by
    rw [hi, LieModel.pt_smul, LieModel.pt_smul, hi, ← Category.assoc, LieTangent.base_scale, Category.assoc])
  have hsβ : ∀ (a : X.presheaf.stalk (centre z)) t, β (a • t) = (Scheme.stalkClosedPointTo z).hom a • β t :=
    fun a t => Mz.inj (by
      rw [hβ, LieModel.pt_smul, LieModel.pt_smul, hβ, ← Category.assoc, LieTangent.base_scale, Category.assoc]
      rfl)
  have honto : ∀ e ∈ M.lat q, ∃ t, i t = e := by
    intro e he
    obtain ⟨w, hw⟩ := (M.mem_lat_iff q e).1 he
    obtain ⟨t, rfl⟩ := M0.onto w hw.1
    refine ⟨t, M.inj ?_⟩
    rw [hi, ((M.extends_iff _ _ _).1 hw).2]
  letI alg : Algebra (X.presheaf.stalk (centre z)) L := (Scheme.stalkClosedPointTo z).hom.toAlgebra
  letI mV : Module (X.presheaf.stalk (centre z)) V := Module.compHom V (Scheme.stalkClosedPointTo z).hom
  have hmV : ∀ (a : X.presheaf.stalk (centre z)) (x : V), a • x = (Scheme.stalkClosedPointTo z).hom a • x :=
    fun _ _ => rfl
  haveI tower : IsScalarTower (X.presheaf.stalk (centre z)) L V :=
    ⟨fun a b x => by rw [Algebra.smul_def, hmV, mul_smul]; rfl⟩
  obtain ⟨M', hM'⟩ := exists_model_of_eq
    (show z = Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk (centre z)) L)) ≫ X.fromSpecStalk (centre z)
      from (LieTangent.spec_centre z).symm) Mz
  let j : T →ₗ[X.presheaf.stalk (centre z)] V :=
    { toFun := β
      map_add' := map_add β
      map_smul' := fun a t => hsβ a t }
  have hbc : IsBaseChange L j := (GlobalTheory.T.lie_model_finite_base_change X G (X.presheaf.stalk (centre z)) (X.fromSpecStalk (centre z)) T M0).2.2
    L V M' j fun t => by
      rw [hM']
      exact congrArg (fun w => w.left) (hβ t)
  refine ⟨T, iT, mT, M0, i, β, hext, hβ, hsi, hsβ, honto, fun ψ hψ => ?_, fun P hP => ?_⟩
  · let ψl : T →ₗ[X.presheaf.stalk (centre z)] L :=
      { toFun := ψ
        map_add' := map_add ψ
        map_smul' := fun a t => by
          rw [hψ, RingHom.id_apply, Algebra.smul_def]
          rfl }
    exact ⟨hbc.lift ψl, fun t => hbc.lift_eq ψl t⟩
  · refine eq_top_iff.2 fun x _ => ?_
    exact hbc.inductionOn x (· ∈ P) P.zero_mem hP (fun c n hn => P.smul_mem c hn) (fun _ _ => P.add_mem)
end GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FrameVal
