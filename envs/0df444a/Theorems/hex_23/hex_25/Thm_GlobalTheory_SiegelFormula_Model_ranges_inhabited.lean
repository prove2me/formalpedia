-- Prove2me | Theorems.hex_23.hex_25.Thm_GlobalTheory_SiegelFormula_Model_ranges_inhabited
-- name    : GlobalTheory.SiegelFormula.Model.ranges_inhabited
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:33:24.955696+00:00
-- url     : https://prove2.me/theorems/23259f34-9995-5cee-8491-3b5914a85a2e
-- title:
--   Model: ranges inhabited
-- statement:
--   The Model construction uses the ranges inhabited property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/FirstClauseRankZero.lean#L87-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/FirstClauseRankZero.lean#L87-L94

import Mathlib
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_bd.hex_9c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLw
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_e2.hex_68.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IntegrableOfIsAniso
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FirstClauseRankZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct ENNReal Matrix Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Eis
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SiegelFormula GlobalTheory.SiegelFormula.Model
variable {D : D7}

theorem GlobalTheory.SiegelFormula.Model.ranges_inhabited (D : D7) :
    (∃ A B : HSp D, 1 ≤ A.rank ∧ Formalism.MainNotions.SchurIrreducible.wittIdx B = 0 ∧ 2 * A.rank < B.rank) ∧
    (∃ A B : HSp D, 1 ≤ A.rank ∧ Formalism.MainNotions.SchurIrreducible.wittIdx B = 0 ∧ 1 ≤ B.rank ∧ B.rank ≤ A.rank) ∧
    (∃ A B : HSp D, 1 ≤ A.rank ∧ 0 < Formalism.MainNotions.SchurIrreducible.wittIdx B ∧ A.rank + Formalism.MainNotions.SchurIrreducible.wittIdx B < B.rank ∧
      2 * A.rank < B.rank) := by sorry
