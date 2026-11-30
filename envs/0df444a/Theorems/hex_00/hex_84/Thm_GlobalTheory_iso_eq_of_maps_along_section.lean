-- Prove2me | Theorems.hex_00.hex_84.Thm_GlobalTheory_iso_eq_of_maps_along_section
-- name    : GlobalTheory.iso_eq_of_maps_along_section
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:44:38.273261+00:00
-- url     : https://prove2.me/theorems/0084daa4-2473-45c3-9a8a-62193ab96388
-- title:
--   Global Theory: iso eq of maps along section
-- statement:
--   The Global Theory construction uses the iso eq of maps along section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsoEqOfMapsAlongSection.lean#L52-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsoEqOfMapsAlongSection.lean#L52-L66

import Mathlib
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj

theorem GlobalTheory.iso_eq_of_maps_along_section {Y S : Scheme.{0}} {L M : LB Y} (hL : ∀ y : Y, ∃ i, y ∈ L.U i)
    (hM : ∀ y : Y, ∃ i, y ∈ M.U i) (p : Y ⟶ S) (e : S ⟶ Y) (he : e ≫ p = 𝟙 _)
    (hp : Function.Surjective p.appTop.hom) {w₁ w₂ : LB.Iso L M} (h₁ : w₁.IsGen) (h₂ : w₂.IsGen)
    {a : LB.Gen (L.pull e)} {b : LB.Gen (M.pull e)}
    (m₁ : LB.Gen.Maps (LB.linCombIso w₁ (K := PUnit) (fun _ => e) (fun _ => 1)) a b)
    (m₂ : LB.Gen.Maps (LB.linCombIso w₂ (K := PUnit) (fun _ => e) (fun _ => 1)) a b) : w₁ = w₂ := by sorry
