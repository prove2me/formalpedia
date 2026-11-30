-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.TranslateEq.exists_inducesOnPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:06:16.098248+00:00
-- url     : https://prove2.me/submissions/ab953d2e-4762-48a2-9832-6513aaa829d7

import Mathlib
import Definitions.hex_96.hex_56.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NonemptyEquivOfCardHom
import Definitions.hex_b7.hex_3f.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_TensorOrderReduction
import Definitions.hex_9f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionMultiplicative
import Definitions.hex_c5.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderValueEval
import Definitions.hex_7a.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionField
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover
import Theorems.hex_0e.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_BT_QFGroup_exists_eq_comp_pt
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.TensorOrderReduction
open scoped TensorProduct
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
namespace GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
theorem _root_.solution (Γ : QFGroup R T) {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {x : Spec (CommRingCat.of R) ⟶ S} {N : ℕ} {i : Γ.G.left ⟶ G.left} (hi : Γ.IsTorsionAlong G x N i)
    (a : G ⟶ G) [IsMonHom a] : ∃ aT : T →* T, InducesOnPts Γ i a aT := by
  let p : T → (Over.mk ((genPt R).hom ≫ x) ⟶ G) := fun t =>
    Over.homMk ((Γ.pt t).left ≫ i) (by
      change ((Γ.pt t).left ≫ i) ≫ G.hom = (genPt R).hom ≫ x
      rw [Category.assoc, hi.isOver, ← Category.assoc, Over.w (Γ.pt t)])
  have hp : ∀ t, (p t).left = (Γ.pt t).left ≫ i := fun t => rfl
  have ex : ∀ t, ∃ u, (Γ.pt u).left ≫ i = (Γ.pt t).left ≫ i ≫ a.left := by
    intro t
    have h1 : p t ^ N = 1 := (hi.kernel _ (p t)).2 ⟨Γ.pt t, rfl⟩
    have h2 : (p t ≫ a) ^ N = 1 := by
      rw [← MonObj.pow_comp, h1, MonObj.one_comp]
    obtain ⟨y, hy⟩ := (hi.kernel _ (p t ≫ a)).1 h2
    obtain ⟨u, hu⟩ := QFGroup.exists_eq_comp_pt R T Γ (FractionRing R) (RingHom.id _) y.left (Over.w y)
    refine ⟨u, ?_⟩
    have hu' : y.left = (Γ.pt u).left := by simpa using hu
    rw [← hu', hy, Over.comp_left, hp, Category.assoc]
  choose α hα using ex
  have inj : ∀ s t, (Γ.pt s).left ≫ i = (Γ.pt t).left ≫ i → s = t := by
    intro s t h
    have h' := hi.inj _ _ _ h
    let q : Spec (CommRingCat.of (FractionRing R)) := (⊥ : PrimeSpectrum (FractionRing R))
    exact Γ.pt_inj _ _ q q (by rw [h'])
  have hmul : ∀ s t, p (s * t) = p s * p t := by
    intro s t
    ext1
    rw [hi.mul _ (Γ.pt s) (Γ.pt t) (p s) (p t) rfl rfl, hp, map_mul]
  have hpa : ∀ t, p (α t) = p t ≫ a := by
    intro t
    ext1
    rw [hp, hα, Over.comp_left, hp, Category.assoc]
  refine ⟨MonoidHom.mk' α fun s t => inj _ _ ?_, hα⟩
  rw [← hp, ← hp, hmul, hpa, hpa, hpa, hmul, MonObj.mul_comp]
end GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
