-- Prove2me | Theorems.hex_48.hex_be.Thm_GlobalTheory_UniformizationSetting_represents_iff
-- name    : GlobalTheory.UniformizationSetting.represents_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:58:05.802612+00:00
-- url     : https://prove2.me/theorems/48be9a7b-0f49-566e-8115-5f0a408a4062
-- title:
--   Uniformization Setting: represents iff
-- statement:
--   The Uniformization Setting construction uses the represents iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsSemiAbelianOfLevel.lean#L394-L436
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsSemiAbelianOfLevel.lean#L394-L436

import Mathlib
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_1a.hex_a0.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_AlgebraLevelSetting
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_02.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EvenCubicUnitEqOne
import Definitions.hex_57.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyMumfordTorusQuotientTower
import Definitions.hex_cb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianAndTqOfIsGt
import Definitions.hex_f6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_MumfordTowerRepWtMulAdd
import Definitions.hex_35.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LiftConnectedOfTrivialUnique
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSemiAbelianOfLevel
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UU
open GlobalTheory.IndefiniteRowSideFullHecke.AlgebraLevelSetting (SymTriv Level Step FormalTorus Lv pr torus_w)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UniformizationSetting

theorem GlobalTheory.UniformizationSetting.represents_iff {A : Type} [CommRing A] [IsLocalRing A] {S : Scheme.{0}} {G : Over S} [GrpObj G]
    [IsCommMonObj G] {P : CP G} {X : Type} [AddCommGroup X] {f : Spec (CommRingCat.of A) ⟶ S}
    {G₁ : Over (Spec (CommRingCat.of A))} [GrpObj G₁] [IsCommMonObj G₁] {F : G₁.left ⟶ G.left}
    {h : F ≫ G.hom = G₁.hom ≫ f} {L : Level P X f G₁ F h} {B : Over S} [GrpObj B] [IsCommMonObj B] {M : CP B}
    (r : L.Red M) (c : 𝟙_ (Over S) ⟶ B) (χ : X) :
    r.Represents c χ ↔ ∃ u : LB.Gen ((LB.LinComb M.L.L (K := Fin 2) ![((toUnit B ≫ c) * 𝟙 B).left, 𝟙 B.left]
      ![-1, 1]).pull (L.Q.q.left ≫ r.toB)), u.IsGen ∧ ∀ j, IsWt L.Q.i _ (u.s j).val χ := by sorry
