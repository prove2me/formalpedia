-- Prove2me | Theorems.hex_39.hex_b9.Thm_GlobalTheory_Mom_sgnCN_succ_ne
-- name    : GlobalTheory.Mom.sgnCN_succ_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:47:47.717864+00:00
-- url     : https://prove2.me/theorems/39b9d938-3bb5-4db3-9b30-c0741c0183f8
-- title:
--   Mom: sgn CN succ ne
-- statement:
--   The Mom construction uses the sgn CN succ ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SubsingletonIdxZero.lean#L155-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SubsingletonIdxZero.lean#L155-L160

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

theorem GlobalTheory.Mom.sgnCN_succ_ne {a b : Fin (2 * r + k + 1)} (ha : k - 1 ≤ a.val) (hb : b.val = a.val + 1) :
    sgnCN k r a ≠ sgnCN k r b := by sorry
