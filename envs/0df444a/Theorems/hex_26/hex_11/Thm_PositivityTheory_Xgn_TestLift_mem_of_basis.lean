-- Prove2me | Theorems.hex_26.hex_11.Thm_PositivityTheory_Xgn_TestLift_mem_of_basis
-- name    : PositivityTheory.Xgn.TestLift.mem_of_basis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:03:57.863876+00:00
-- url     : https://prove2.me/theorems/26111a97-b840-5887-a706-bda6e9b2c98f
-- title:
--   Test Lift: mem of basis
-- statement:
--   The Test Lift construction uses the mem of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TestLiftExists.lean#L129-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TestLiftExists.lean#L129-L134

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

theorem PositivityTheory.Xgn.TestLift.mem_of_basis {V Z : Type} [AddCommGroup V] [Module C V] [AddCommGroup Z] [Module C Z] {r : ℕ}
    (e : Module.Basis (Fin r) C V) (T : V →ₗ[C] Z) (M : AddSubgroup Z)
    (hM : ∀ a ∈ RC, ∀ z ∈ M, a • z ∈ M) (hT : ∀ k, T (e k) ∈ M) (x : V) (hx : ∀ k, e.repr x k ∈ RC) :
    T x ∈ M := by sorry
