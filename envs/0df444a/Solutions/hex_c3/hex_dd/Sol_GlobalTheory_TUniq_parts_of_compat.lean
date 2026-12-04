-- Prove2me | solution 1 for GlobalTheory.TUniq.parts_of_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:42:14.9332+00:00
-- url     : https://prove2.me/submissions/cc58bd37-03a1-477f-bf59-8afe547c9221

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_bb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordOfRatio
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Definitions.hex_e7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MemIdealOfOfDense
import Definitions.hex_ea.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapCompRingHomComp
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSchemeMapOfProjectiveCoordinates
import Definitions.hex_49.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocalMultiplicationPullbackThetaEmbedding
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBase
import Definitions.hex_29.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAlgClosedJoinOfMemRange
import Definitions.hex_fb.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoOfCompat
import Definitions.hex_f0.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FixGeometricTorsion
import Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelIsoUniqueOfDenseCommonFibres
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_26.hex_63.Thm_GlobalTheory_TUniq_Compat_fibre
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_7c.hex_ca.Thm_GlobalTheory_TUniq_ext_of_geoGood
import Theorems.hex_42.hex_57.Thm_GlobalTheory_ThetaPtMove_over_one
import Theorems.hex_ba.hex_02.Thm_GlobalTheory_isReduced_of_smooth_of_isReduced
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.TUniq
open ReciprocityTheory.ChartRestriction.G.Out
variable {o : Type} [CommRing o] {g N' : ℕ} {J : Type} {b : TBase o (N' ^ 2)} {S : Scheme.{0}} {s : S ⟶ Sp o}
namespace GlobalTheory.TUniq
theorem _root_.solution [IsReduced S] (h₁ : Laws) {k : ℕ} {b : TBase o k} {t t' : TObj g k J b s} {Sg : Set S}
    (hd : Dense Sg) (hg : GeoGood t t' Sg) {φ : t.A.left ⟶ t'.A.left} {φ' : t'.A.left ⟶ t.A.left}
    (h : Compat t t' (𝟙 _) φ) (h' : Compat t' t (𝟙 _) φ') : IsGrpPullback t.A t'.A (𝟙 _) φ ∧
      (∀ i, (t.pt i).left ≫ φ = 𝟙 _ ≫ (t'.pt i).left) ∧ ∀ j, (t.act j).left ≫ φ = φ ≫ (t'.act j).left := by
  have inv : ∀ {t t' : TObj g k J b s} {φ : t.A.left ⟶ t'.A.left} {φ' : t'.A.left ⟶ t.A.left}, GeoGood t t' Sg →
      Compat t t' (𝟙 _) φ → Compat t' t (𝟙 _) φ' → φ ≫ φ' = 𝟙 _ := fun {t t' φ φ'} hg h h' => by
    have := t.ab.smooth
    have := t.ab.proper
    have := GlobalTheory.isReduced_of_smooth_of_isReduced t.A.hom
    refine ext_of_geoGood hd hg t.A.hom t.A.hom
      (by rw [Category.assoc, h'.1, Category.id_comp, h.1, Category.id_comp]) (Category.id_comp _)
      fun K _ _ su u x ψ ψ' a a' y hy => ?_
    rw [← a.1.1.lift_fst y (𝟙 _) (hy.trans (Category.id_comp _).symm), Category.assoc, Category.assoc,
      ← Category.assoc ψ, h.fibre a a', h'.fibre a' a, Category.comp_id]
  have := t.ab.smooth
  have := t'.ab.proper
  have := GlobalTheory.isReduced_of_smooth_of_isReduced t.A.hom
  have w : φ ≫ t'.A.hom = t.A.hom := h.1.trans (Category.id_comp _)
  let e : t.A ≅ t'.A := Over.isoMk ⟨φ, φ', inv hg h h', inv hg.symm h' h⟩ w
  have sec : ∀ (c : S ⟶ t.A.left) (c' : S ⟶ t'.A.left), c ≫ t.A.hom = 𝟙 _ → c' ≫ t'.A.hom = 𝟙 _ →
      (∀ (K : Type) [Field K] (su : Sp K ⟶ Sp o) (u : TObj g k J b su) (x : Sp K ⟶ S) (ψ : u.A.left ⟶ t.A.left)
        (ψ' : u.A.left ⟶ t'.A.left), MapBy u t x ψ → MapBy u t' x ψ' →
          ∃ z : Sp K ⟶ u.A.left, x ≫ c = z ≫ ψ ∧ x ≫ c' = z ≫ ψ') → c ≫ φ = c' := fun c c' hc hc' H =>
    ext_of_geoGood hd hg (𝟙 S) t'.A.hom (by rw [Category.assoc, w, hc]) hc' fun K _ _ su u x ψ ψ' a a' y hy => by
      obtain ⟨z, z₁, z₂⟩ := H K su u x ψ ψ' a a'
      rw [Category.comp_id] at hy
      rw [hy, ← Category.assoc, z₁, z₂, Category.assoc, h.fibre a a']
  have one : ∀ A : Over S, ∀ [GrpObj A], (1 : baseOver S ⟶ A).left = (η[A]).left := fun A _ => Category.id_comp _
  have : IsMonHom e.hom := h₁.rigidity S t.A t'.A t.ab t'.ab e.hom (Over.OverMorphism.ext (sec _ _ (Over.w _) (Over.w _)
    fun K _ su u x ψ ψ' a a' => by
      have hτ : x ≫ (baseOver S).hom = (baseOver (Sp K)).hom ≫ x :=
        (Category.comp_id _).trans (Category.id_comp _).symm
      refine ⟨(1 : baseOver _ ⟶ u.A).left, ?_, ?_⟩
      · exact (congrArg _ (one _).symm).trans
          (ThetaPtMove.over_one a.1 (T := baseOver _) (T₀ := baseOver S) x hτ)
      · exact (congrArg _ (one _).symm).trans
          (ThetaPtMove.over_one a'.1 (T := baseOver _) (T₀ := baseOver S) x hτ)))
  refine ⟨isGrpPullback_of_iso e, fun i => (sec _ _ (Over.w _) (Over.w _) fun K _ su u x ψ ψ' a a' =>
    ⟨(u.pt i).left, (a.2.2.1 i).symm, (a'.2.2.1 i).symm⟩).trans (Category.id_comp _).symm, fun j => ?_⟩
  refine ext_of_geoGood hd hg t.A.hom t'.A.hom (by rw [Category.assoc, w, Over.w]) (by rw [Category.assoc, Over.w, w])
    fun K _ _ su u x ψ ψ' a a' y hy => ?_
  rw [← a.1.1.lift_fst y (𝟙 _) (hy.trans (Category.id_comp _).symm), Category.assoc, Category.assoc,
    ← Category.assoc ψ, ← Category.assoc ψ, ← a.2.2.2, Category.assoc, h.fibre a a', a'.2.2.2]
end GlobalTheory.TUniq
