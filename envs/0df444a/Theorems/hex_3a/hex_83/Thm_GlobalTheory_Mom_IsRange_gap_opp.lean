-- Prove2me | Theorems.hex_3a.hex_83.Thm_GlobalTheory_Mom_IsRange_gap_opp
-- name    : GlobalTheory.Mom.IsRange.gap_opp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:56:08.912294+00:00
-- url     : https://prove2.me/theorems/3a83a69c-8634-5369-b1c5-fbf42323e665
-- title:
--   Is Range: gap opp
-- statement:
--   The Is Range construction uses the gap opp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SubsingletonIdxZero.lean#L141-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SubsingletonIdxZero.lean#L141-L153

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

theorem GlobalTheory.Mom.IsRange.gap_opp {lam : Fin (2 * r + k + 1) → ℝ} {c h q : ℝ} (H : IsRange k r lam c h q)
    {a b : Fin (2 * r + k + 1)} (hab : sgnCN k r a ≠ sgnCN k r b) : 100 * q ≤ |lam a - lam b| := by sorry
