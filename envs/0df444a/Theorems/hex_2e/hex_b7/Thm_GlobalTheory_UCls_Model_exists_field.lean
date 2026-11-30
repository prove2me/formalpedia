-- Prove2me | Theorems.hex_2e.hex_b7.Thm_GlobalTheory_UCls_Model_exists_field
-- name    : GlobalTheory.UCls.Model.exists_field
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:20:37.270779+00:00
-- url     : https://prove2.me/theorems/2eb75491-969f-53e9-b79b-5c9d66bfecaa
-- title:
--   Model: exists field
-- statement:
--   The Model construction uses the exists field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/PosOfTorusNoLe.lean#L42-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/PosOfTorusNoLe.lean#L42-L57

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_00.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_OneAddZeta21PowSevenAddPowFourteenEqZero
import Definitions.hex_3b.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_SingleMemIntVec
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_31.hex_9c.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_MuCardLeTwo
import Definitions.hex_39.hex_b7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PosOfTorusNoLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Model
open NumberField Matrix GlobalTheory.AdLat ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Inst
open GlobalTheory.Up.Definite

theorem GlobalTheory.UCls.Model.exists_field : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsCMField E),
    Unr E ∧ ∀ u : E, IsOfFinOrder u → u = 1 ∨ u = -1 := by sorry
