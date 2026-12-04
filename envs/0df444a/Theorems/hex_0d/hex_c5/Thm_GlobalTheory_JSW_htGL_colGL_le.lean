-- Prove2me | Theorems.hex_0d.hex_c5.Thm_GlobalTheory_JSW_htGL_colGL_le
-- name    : GlobalTheory.JSW.htGL_colGL_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:50:30.920729+00:00
-- url     : https://prove2.me/theorems/0dc543a9-9dde-5e12-bc9b-91153d90115e
-- title:
--   JSW: ht GL col GL le
-- statement:
--   The JSW construction uses the ht GL col GL le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKerOpRowFreqColGL.lean#L29-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKerOpRowFreqColGL.lean#L29-L48

import Mathlib
import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableToGLEntry
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_63.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentLowerRowsLeviSetClosedSubgroup
import Definitions.hex_54.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKerOpRowFreqColGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.JSW
open scoped FourierTransform ContDiff
noncomputable section
open GlobalTheory GlobalTheory.JSW

theorem GlobalTheory.JSW.htGL_colGL_le {a : ℕ} (r : ℕ) (x : Fin a → ℂ) :
    htGL (colGL r x) ≤ 1 + 2 * (a : ℝ) ^ 2 * (1 + ‖x‖) := by sorry
