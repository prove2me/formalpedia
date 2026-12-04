-- Prove2me | solution 1 for GlobalTheory.TUniq.coord_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:45:07.754944+00:00
-- url     : https://prove2.me/submissions/bbdf161c-88a6-4e84-912a-96b54628c1a8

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
import Theorems.hex_38.hex_3a.Thm_GlobalTheory_TUniq_exists_lift
import Theorems.hex_fe.hex_2a.Thm_GlobalTheory_TUniq_emb_fibre
import Theorems.hex_65.hex_4f.Thm_GlobalTheory_PushInv_exists_lift
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_b5.hex_b7.Thm_GlobalTheory_TUniq_emb_unique
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed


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
theorem _root_.solution (h₁ : Laws) (h₂ : Laws2) {t t' : TObj g (N' ^ 2) J b s} {m : ℕ} (hm : m ∣ N') (ho : Odd m)
    {T : Over S} (hT : IsAffine T.left) {σ σ'} (H : t.Emb m T σ) (H' : t'.Emb m T σ') {K : Type} [Field K]
    {su : Sp K ⟶ Sp o} {u : TObj g (N' ^ 2) J b su} {x : Sp K ⟶ S} {ψ : u.A.left ⟶ t.A.left}
    {ψ' : u.A.left ⟶ t'.A.left} (h : MapBy u t x ψ) (h' : MapBy u t' x ψ') (x₀ : Sp K ⟶ T.left) (hx : x₀ ≫ T.hom = x)
    {B : Type} [Field B] (z : Sp B ⟶ u.A.left) {y : Sp B ⟶ (T ⊗ t.A).left} {y' : Sp B ⟶ (T ⊗ t'.A).left}
    (e₁ : y ≫ (fst T t.A).left = z ≫ u.A.hom ≫ x₀) (e₂ : y ≫ (snd T t.A).left = z ≫ ψ)
    (e₁' : y' ≫ (fst T t'.A).left = z ≫ u.A.hom ≫ x₀) (e₂' : y' ≫ (snd T t'.A).left = z ≫ ψ') {w}
    (hw : SecCoord _ σ y w) : SecCoord _ σ' y' w := by
  obtain ⟨σ₁, H₁, c₁⟩ := emb_fibre h₂ hm hT H h x₀ hx
  obtain ⟨σ₁', H₁', c₁'⟩ := emb_fibre h₂ hm hT H' h' x₀ hx
  obtain ⟨y₁, a₁, a₂⟩ := exists_lift (A := u.A) (T := baseOver _) (z ≫ u.A.hom) z (Category.comp_id _)
  have : Subsingleton (baseOver (Sp K)).left := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  refine (c₁' B y₁ y' ?_ ?_ w).1 (emb_unique h₁.globalFns u ho H₁ H₁' y₁ ((c₁ B y₁ y ?_ ?_ w).2 hw))
  · rw [← Category.assoc, a₁, e₁', Category.assoc]
  · rw [← Category.assoc, a₂, e₂']
  · rw [← Category.assoc, a₁, e₁, Category.assoc]
  · rw [← Category.assoc, a₂, e₂]
end GlobalTheory.TUniq
