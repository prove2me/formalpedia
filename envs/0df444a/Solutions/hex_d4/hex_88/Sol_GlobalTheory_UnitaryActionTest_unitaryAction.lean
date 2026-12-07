-- Prove2me | solution 1 for GlobalTheory.UnitaryActionTest.unitaryAction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:14:31.593255+00:00
-- url     : https://prove2.me/submissions/a72aa666-5ac1-4ed5-9a3c-903fcc858986

import Mathlib
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DefiniteUnitaryAction
import Definitions.hex_e6.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupActsUnitarily
import Definitions.hex_35.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_TwistSurvey_ActsUnitarilyOfClauses
import Theorems.hex_13.hex_12.Thm_GlobalTheory_UnitaryActionTest_actsUnitarily_of_clauses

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
namespace GlobalTheory.UnitaryActionTest
theorem _root_.solution : UnitaryAction := fun _ _ _ _ _ _ _ _ _ _ _ R _ h =>
  actsUnitarily_of_clauses R h.models.HE h.models.gE h.models.ν0 h.models.HW h.models.gW h.models.νW h.fam.tie
    h.models.cX h.models.cV
end GlobalTheory.UnitaryActionTest
