-- Prove2me | Theorems.hex_25.hex_52.Thm_PositivityTheory_Xgn_TestLift_graph_bc
-- name    : PositivityTheory.Xgn.TestLift.graph_bc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:03:57.396199+00:00
-- url     : https://prove2.me/theorems/25522003-a78d-5306-b491-4bea02863984
-- title:
--   Test Lift: graph bc
-- statement:
--   The Test Lift construction uses the graph bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TestLiftExists.lean#L24-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TestLiftExists.lean#L24-L58

import Mathlib
import Definitions.hex_5e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FromNAdd
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_4c.hex_0d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharacterDataBaseChange
import Definitions.hex_06.hex_9f.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestLiftExists
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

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

theorem PositivityTheory.Xgn.TestLift.graph_bc {o Ω C : Type} [CommRing o] [Field Ω] [Field C] [Algebra o C] [Algebra Ω C]
    (RC : Subalgebra o C) {m k : ℕ} {w : Ω} (hw : w ≠ 0) (L₁ : AddSubgroup (Fin m → Ω))
    (L₂ : AddSubgroup (Fin k → Ω)) (f : (Fin m → Ω) →ₗ[Ω] (Fin k → Ω))
    (G : AddSubgroup ((Fin m → Ω) × (Fin k → Ω)))
    (hG : ∀ z, z ∈ G ↔ w • z.1 ∈ L₁ ∧ z.2 - f z.1 ∈ L₂) (a : Fin m → C) (b : Fin k → C) :
    (a, b) ∈ spanOver RC (Prod.map (bcMap Ω C _) (bcMap Ω C _) '' G) ↔
      algebraMap Ω C w • a ∈ spanOver RC (bcMap Ω C _ '' L₁) ∧
        b - bcLin C f a ∈ spanOver RC (bcMap Ω C _ '' L₂) := by sorry
