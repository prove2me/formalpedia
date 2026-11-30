-- Prove2me | solution 1 for GlobalTheory.ZV.GraphSystem.exists_product_system
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:28:58.277606+00:00
-- url     : https://prove2.me/submissions/efc1228f-5c5c-4d45-84fe-20c41e655bf0

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_69.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSegreCoordinates
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_24.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MemSubringOfLocalInverse
import Theorems.hex_58.hex_60.Thm_GlobalTheory_ZV_GraphSystem_secCoord_prod
import Theorems.hex_4d.hex_6c.Thm_GlobalTheory_ZV_GraphSystem_graphIdeal_eq
import Theorems.hex_ab.hex_04.Thm_GlobalTheory_ZV_GraphSystem_vAmp_prod
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_b1.hex_04.Thm_GlobalTheory_CechPic_cls_div
import Theorems.hex_22.hex_fb.Thm_GlobalTheory_CechPic_cls_tens
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_51.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_div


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
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.ZV GlobalTheory.ZV.GraphSystem
open GlobalTheory.CechPic GlobalTheory.EndOnTorsion GlobalTheory.AmpleSpan
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.ZV.GraphSystem
theorem _root_.solution : ∀ (K σ₁ σ₂ : Type) [Field K] [Finite σ₁] [Finite σ₂] (Y X₁ X₂ : Scheme.{0}) (s : Y ⟶ Sp K) (p₁ : X₁ ⟶ Sp K) (p₂ : X₂ ⟶ Sp K) (M₁ : LB X₁) (M₂ : LB X₂) (th₁ : σ₁ → M₁.Sec) (th₂ : σ₂ → M₂.Sec) (a₁ : Y ⟶ X₁) (a₂ : Y ⟶ X₂), M₁.IsLB → M₂.IsLB → VAmp p₁ M₁ th₁ → VAmp p₂ M₂ th₂ → IsClosedImmersion a₁ → a₁ ≫ p₁ = s → a₂ ≫ p₂ = s → ∃ (M : LB Y) (th : σ₁ × σ₂ → M.Sec), M.IsLB ∧ VAmp s M th ∧ LBIso (LB.div M (M₁.pull a₁)) (M₂.pull a₂) ∧ graphIdeal s M₁ th₁ a₁ M₂ th₂ a₂ = idealOf s M th (𝟙 Y) ∧ (∀ (R : Type) [CommRing R] (y : Sp R ⟶ Y) v₁ v₂, SecCoord M₁ th₁ (y ≫ a₁) v₁ → SecCoord M₂ th₂ (y ≫ a₂) v₂ → SecCoord M th y (fun i => v₁ i.1 * v₂ i.2)) ∧ ∀ i i' : σ₁ × σ₂, (∀ j, (th₁ i.1).f j = (th₁ i'.1).f j) → (∀ j, (th₂ i.2).f j = (th₂ i'.2).f j) → ∀ j, (th i).f j = (th i').f j := by
  intro K σ₁ σ₂ _ _ _ Y X₁ X₂ s p₁ p₂ M₁ M₂ th₁ th₂ a₁ a₂ h₁ h₂ V₁ V₂ _ e₁ _
  have k₁ := pull_isLB h₁ a₁
  have k₂ := pull_isLB h₂ a₂
  have k := isLB_tens k₁ k₂
  refine ⟨_, fun i => prodSec a₁ a₂ (th₁ i.1) (th₂ i.2), k, e₁ ▸ vAmp_prod a₁ a₂ h₁ h₂ V₁ V₂, ?_,
    graphIdeal_eq a₁ a₂ s h₁ h₂ th₁ th₂, fun R _ y v₁ v₂ => secCoord_prod a₁ a₂, fun i i' u₁ u₂ j => ?_⟩
  · rw [← cls_eq_iff (LB.isLB_div k k₁) k₂, cls_div k k₁, cls_tens k₁ k₂, add_sub_cancel_left]
  · show resG Y _ ((a₁.appLE _ _ _).hom ((th₁ i.1).f _)) * resG Y _ ((a₂.appLE _ _ _).hom ((th₂ i.2).f _)) =
      resG Y _ ((a₁.appLE _ _ _).hom ((th₁ i'.1).f _)) * resG Y _ ((a₂.appLE _ _ _).hom ((th₂ i'.2).f _))
    rw [u₁, u₂]
end GlobalTheory.ZV.GraphSystem
