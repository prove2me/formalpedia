-- Prove2me | Theorems.hex_36.hex_09.Thm_GlobalTheory_BundleExt_exists_iso_of_flat
-- name    : GlobalTheory.BundleExt.exists_iso_of_flat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:44:02.618804+00:00
-- url     : https://prove2.me/theorems/3609c13c-ccaf-5f1c-9af2-e7332a9e0cbc
-- title:
--   Bundle Ext: exists iso of flat
-- statement:
--   The Bundle Ext construction uses the exists iso of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsBundleIsoExtendingGeneric.lean#L214-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsBundleIsoExtendingGeneric.lean#L214-L245

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_8a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompletedPointOfThickenings
import Definitions.hex_81.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoAgreesOnCompletePointsStatement
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqClosedPointOfNotMemRange
import Definitions.hex_99.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsBundleIsoExtendingGeneric
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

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
open GlobalTheory GlobalTheory.BundleExt
open TopologicalSpace
variable {X₀ X Y : Scheme.{0}}

theorem GlobalTheory.BundleExt.exists_iso_of_flat [IsIntegral X] [IsLocallyNoetherian X] (q₀ : X₀ ⟶ X) [IsOpenImmersion q₀] [IsDominant q₀]
    {L : LB Y} {L' : LB X} (hL : L.IsLB) (hL' : L'.IsLB) (ψ : X ⟶ Y) (F : X₀ ⟶ Y) (hF : F = q₀ ≫ ψ)
    (w : LB.Iso (L'.pull q₀) (L.pull F)) (hw : w.IsGen)
    (H : ∀ x : X, x ∉ Set.range q₀ → ∃ (T : Scheme.{0}) (g : T ⟶ X) (j : L.ι) (k : L'.ι) (v : Γ(T, ⊤)ˣ), Flat g ∧
      x ∈ Set.range g ∧ ψ x ∈ L.U j ∧ x ∈ L'.U k ∧ ∀ (Z : Scheme.{0}) (ρ : Z ⟶ T) (r : Z ⟶ X₀), r ≫ q₀ = ρ ≫ g →
        ∀ z : Z, Geo.Tor.gw w r z j (fun _ => k) = gm ρ z ⊤ v) :
    ∃ w' : LB.Iso L' (L.pull ψ), w'.IsGen ∧ ∀ (T : Scheme.{0}) (g : T ⟶ X) (j : L.ι) (k : L'.ι) (v : Γ(T, ⊤)ˣ),
      Flat g → (∀ (Z : Scheme.{0}) (ρ : Z ⟶ T) (r : Z ⟶ X₀), r ≫ q₀ = ρ ≫ g →
        ∀ z : Z, Geo.Tor.gw w r z j (fun _ => k) = gm ρ z ⊤ v) →
      ∀ (Z : Scheme.{0}) (ρ : Z ⟶ T) (z : Z), ψ (g (ρ z)) ∈ L.U j → g (ρ z) ∈ L'.U k →
        Geo.Tor.gw w' (ρ ≫ g) z j k = gm ρ z ⊤ v := by sorry
