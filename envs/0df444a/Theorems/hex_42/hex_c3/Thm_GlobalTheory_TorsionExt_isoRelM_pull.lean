-- Prove2me | Theorems.hex_42.hex_c3.Thm_GlobalTheory_TorsionExt_isoRelM_pull
-- name    : GlobalTheory.TorsionExt.isoRelM_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:40:16.96425+00:00
-- url     : https://prove2.me/theorems/42c342c2-f1ee-533b-a31d-22c084af6ea6
-- title:
--   Torsion Ext: iso Rel M pull
-- statement:
--   The Torsion Ext construction uses the iso Rel M pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/QkToAkUInvariantUnderFieldEmbedding.lean#L31-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/QkToAkUInvariantUnderFieldEmbedding.lean#L31-L56

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Definitions.hex_a7.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPhiRelSmul
import Definitions.hex_73.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PowEqOneOfPush
import Definitions.hex_18.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThetaActs
import Definitions.hex_b9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PtEqOfProportional
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.TorsionExt
open GlobalTheory.FieldBaseChange GlobalTheory.ThetaScalar

theorem GlobalTheory.TorsionExt.isoRelM_pull {Y Y' Y'' X₁ X₂ Z Z' : Scheme.{0}} {L₁ : LB X₁} {L₂ : LB X₂} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    {w : LB.Iso (L₁.pull f₁) (L₂.pull f₂)} {m : Y' ⟶ Y} {k : ℕ} {g₁ : Z ⟶ X₁} {h : Y' ⟶ Z} {g₂ : Y' ⟶ X₂}
    {S S' : Type} [CommRing S] [CommRing S'] {f : S →+* S'}
    {π : Z ⟶ Spec (CommRingCat.of S)} {π' : Z' ⟶ Spec (CommRingCat.of S')}
    {ϖ : Y' ⟶ Spec (CommRingCat.of S)} {ϖ' : Y'' ⟶ Spec (CommRingCat.of S')}
    {a : SecOver π (LB.LinComb L₁ (K := Fin 1) (fun _ => g₁) (fun _ => (k : ℤ)))}
    {b : SecOver ϖ (LB.LinComb L₂ (K := Fin 1) (fun _ => g₂) (fun _ => (k : ℤ)))}
    (H : GeneratorPullback.IsoRelM L₁ L₂ f₁ f₂ w m k g₁ h a g₂ (𝟙 _) b) {q : Z' ⟶ Z} {n : Y'' ⟶ Y'}
    (hq : q ≫ π = π' ≫ Spec.map (CommRingCat.ofHom f)) (hn : n ≫ ϖ = ϖ' ≫ Spec.map (CommRingCat.ofHom f))
    {g₁' : Z' ⟶ X₁} {g₂' : Y'' ⟶ X₂} (e₁ : ∀ _ : Fin 1, g₁' = q ≫ g₁) (e₂ : ∀ _ : Fin 1, g₂' = n ≫ g₂)
    {m' : Y'' ⟶ Y} (hm : n ≫ m = m') {h' : Y'' ⟶ Z'} (hh : h' ≫ q = n ≫ h) :
    GeneratorPullback.IsoRelM L₁ L₂ f₁ f₂ w m' k g₁' h'
      (pullOver L₁ (fun _ => (k : ℤ)) (φ := fun _ : Fin 1 => g₁) (φ' := fun _ => g₁') hq e₁ a) g₂' (𝟙 _)
      (pullOver L₂ (fun _ => (k : ℤ)) (φ := fun _ : Fin 1 => g₂) (φ' := fun _ => g₂') hn e₂ b) := by sorry
