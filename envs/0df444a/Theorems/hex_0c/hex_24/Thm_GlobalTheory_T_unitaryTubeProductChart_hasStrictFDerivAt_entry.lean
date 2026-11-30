-- Prove2me | Theorems.hex_0c.hex_24.Thm_GlobalTheory_T_unitaryTubeProductChart_hasStrictFDerivAt_entry
-- name    : GlobalTheory.T.unitaryTubeProductChart_hasStrictFDerivAt_entry
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:52:23.799228+00:00
-- url     : https://prove2.me/theorems/0c24b02c-47e9-5773-a965-39f3f569c7dd
-- title:
--   T: unitary Tube Product Chart has Strict FDeriv At entry
-- statement:
--   The T construction uses the unitary Tube Product Chart has Strict FDeriv At entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryTubeProductChartHasStrictFDerivAtEntryStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryTubeProductChartHasStrictFDerivAtEntryStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryTubeProductChartHasStrictFDerivAtEntry
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_38.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryTubeProductChartHasStrictFDerivAtEntryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Tube
open scoped InnerProductSpace ENNReal ComplexConjugate
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitaryTubeProductChart_hasStrictFDerivAt_entry : ∀ (k : ℕ) (η : ℝ) (i j : Fin (k + 1)), ∃ D : Par k →L[ℝ] ℂ, HasStrictFDerivAt (fun x : Par k => chart η x i j) D 0 ∧ ∀ v, D v = tang η v i j := by sorry
