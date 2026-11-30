-- Prove2me | Theorems.hex_0a.hex_49.Thm_GlobalTheory_SmChart_contDiff_oneProd_sup
-- name    : GlobalTheory.SmChart.contDiff_oneProd_sup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:59:27.200374+00:00
-- url     : https://prove2.me/theorems/0a496db2-ed70-5198-82d8-2cdb08554d7c
-- title:
--   Sm Chart: cont Diff one Prod sup
-- statement:
--   The Sm Chart construction uses the cont Diff one Prod sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmoothVectorsLieIff.lean#L375-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmoothVectorsLieIff.lean#L375-L380

import Mathlib
import Definitions.hex_f6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LinMulti
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_46.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ISmulOneMemUnitaryLie
import Definitions.hex_e8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsLieIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S GlobalTheory.Ell Filter
open scoped InnerProductSpace ContDiff Topology
open GlobalTheory GlobalTheory.SmChart
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.SmChart.contDiff_oneProd_sup {d : ℕ} (Y : Fin d → Matrix (Fin n) (Fin n) ℂ) : ContDiff ℝ ∞ (oneProd Y) := by sorry
