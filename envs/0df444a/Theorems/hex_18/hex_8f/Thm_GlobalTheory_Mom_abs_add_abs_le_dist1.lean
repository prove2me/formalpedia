-- Prove2me | Theorems.hex_18.hex_8f.Thm_GlobalTheory_Mom_abs_add_abs_le_dist1
-- name    : GlobalTheory.Mom.abs_add_abs_le_dist1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:49:57.811176+00:00
-- url     : https://prove2.me/theorems/188fdb36-e251-4f33-8cf7-64a30a08d032
-- title:
--   Mom: abs add abs le dist1
-- statement:
--   The Mom construction uses the abs add abs le dist1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SubsingletonIdxZero.lean#L191-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SubsingletonIdxZero.lean#L191-L194

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Mom
attribute [instance] HRep.nG HRep.iP
variable {k r : ℕ}

theorem GlobalTheory.Mom.abs_add_abs_le_dist1 {n : ℕ} (μ lam : Fin n → ℝ) {a b : Fin n} (hab : a ≠ b) :
    |μ a - lam a| + |μ b - lam b| ≤ dist1 μ lam := by sorry
