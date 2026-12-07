-- Prove2me | Theorems.hex_13.hex_12.Thm_GlobalTheory_UnitaryActionTest_actsUnitarily_of_clauses
-- name    : GlobalTheory.UnitaryActionTest.actsUnitarily_of_clauses
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:28:02.63367+00:00
-- url     : https://prove2.me/theorems/1312318c-6583-5faf-ac81-6746b72ee5e2
-- title:
--   Unitary Action Test: acts Unitarily of clauses
-- statement:
--   The Unitary Action Test construction uses the acts Unitarily of clauses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/TwistSurvey/ActsUnitarilyOfClauses.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/TwistSurvey/ActsUnitarilyOfClauses.lean#L16-L22

import Mathlib
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DefiniteUnitaryAction
import Definitions.hex_e6.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupActsUnitarily
import Definitions.hex_35.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_TwistSurvey_ActsUnitarilyOfClauses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction
open scoped ComplexOrder
open GlobalTheory GlobalTheory.UnitaryActionTest
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.UnitaryActionTest.actsUnitarily_of_clauses (R : RealDat D A Ks) (hE : R.models_HE) (gE : R.models_gE) (h0 : R.models_ν0)
    (hW : R.models_HW) (gW : R.models_gW) (hν : R.models_νW) (ht : R.fam_tie) (hX : R.models_cX) (hV : R.models_cV) :
    ActsUnitarily R := by sorry
