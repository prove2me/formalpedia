-- Prove2me | Theorems.hex_2b.hex_ca.Thm_PositivityTheory_Xgn_TestLift_onto_of_mod
-- name    : PositivityTheory.Xgn.TestLift.onto_of_mod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:03:32.969137+00:00
-- url     : https://prove2.me/theorems/2bcaebbf-b4d7-5f43-a2a3-4d4be0ac3174
-- title:
--   Test Lift: onto of mod
-- statement:
--   The Test Lift construction uses the onto of mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TestLiftExists.lean#L136-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TestLiftExists.lean#L136-L183

import Mathlib
import Definitions.hex_5e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FromNAdd
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_4c.hex_0d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharacterDataBaseChange
import Definitions.hex_06.hex_9f.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestLiftExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestLift
open PositivityTheory.Xgn.A_graph_restrict_bc GlobalTheory.CompanionTheory.Ar.Num.FamEx.TestPt
variable {o C : Type} [CommRing o] [Field C] [Algebra o C] {RC : Subalgebra o C}
  {v : Valuation C NNReal}

theorem PositivityTheory.Xgn.TestLift.onto_of_mod (hv : ∀ c, c ∈ RC ↔ v c ≤ 1) {w : C} (hw : v w < 1) {s n : ℕ}
    {om : AddSubgroup (Fin s → C)} (hom : LocFree RC s om) (q : (Fin n → C) →ₗ[C] (Fin s → C))
    (h : ∀ z ∈ om, ∃ b ∈ stdLat RC (Fin n), ∃ z' ∈ om, z = q b + w • z') :
    ∀ z ∈ om, ∃ b ∈ stdLat RC (Fin n), q b = z := by sorry
