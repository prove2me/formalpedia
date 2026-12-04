-- Prove2me | Theorems.hex_39.hex_3d.Thm_GlobalTheory_SiegelFormula_Model_exists_evalSeminorm
-- name    : GlobalTheory.SiegelFormula.Model.exists_evalSeminorm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:34:23.239456+00:00
-- url     : https://prove2.me/theorems/393de2b9-35d9-58de-ac7e-84745e22ea92
-- title:
--   Model: exists eval Seminorm
-- statement:
--   The Model construction uses the exists eval Seminorm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/FirstClauseRankZero.lean#L106-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/FirstClauseRankZero.lean#L106-L112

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

theorem GlobalTheory.SiegelFormula.Model.exists_evalSeminorm {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (x : κ → AdeleRing (𝓞 F) F)
    (c : NNReal) : ∃ ν : Seminorm ℂ (WeilM.schA F κ), IsContSeminorm ν ∧ ∀ φ, ν φ = c * ‖φ.1 x‖ := by sorry
