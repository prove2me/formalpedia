-- Prove2me | Theorems.hex_44.hex_13.Thm_P2M_GlobalTheory_RouteCoords_adjV__add_d63618c78207
-- name    : P2M_GlobalTheory_RouteCoords_adjV__add_d63618c78207
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:50.576822+00:00
-- url     : https://prove2.me/theorems/4413fc24-cfea-5a18-9d89-95d347f9aeb2
-- title:
--   P2 M Global Theory Route Coords adj V  add d63618c78207: P2 M Global Theory Route Coords adj V  add d63618c78207
-- statement:
--   The P2 M Global Theory Route Coords adj V  add d63618c78207 construction uses the P2 M Global Theory Route Coords adj V  add d63618c78207 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrientedHermitianFormQuadSumEqTrace.lean#L265-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrientedHermitianFormQuadSumEqTrace.lean#L265-L272

import Mathlib
import Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnitaryConjugation
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_17.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrientedHermitianFormQuadSumEqTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.WeilM
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.RouteCoords
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {i j : ℕ}

theorem P2M_GlobalTheory_RouteCoords_adjV__add_d63618c78207 (e : Num G i j)
    (x w : Matrix (Fin (spW₁ G i j).rank) (Fin ((spW G i j).rank + (spW₁ G i j).rank)) (AE D)) :
    adjV₁ e (x + w) = adjV₁ e x + adjV₁ e w := by sorry

alias «GlobalTheory».«RouteCoords».«adjV₁_add» := P2M_GlobalTheory_RouteCoords_adjV__add_d63618c78207
