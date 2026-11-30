-- Prove2me | Theorems.hex_08.hex_4d.Thm_GlobalTheory_PrinTwo_DiffSpan_val_mul_le_val_mul_iff
-- name    : GlobalTheory.PrinTwo.DiffSpan.val_mul_le_val_mul_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:29:18.771749+00:00
-- url     : https://prove2.me/theorems/084d5b6c-feee-4345-b410-1f5b87a3f040
-- title:
--   Diff Span: val mul le val mul iff
-- statement:
--   The Diff Span construction uses the val mul le val mul iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferenceSpanLeStableSubspace.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferenceSpanLeStableSubspace.lean#L15-L26

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_43.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BallIndicatorSmallerBallsSumStatement
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferenceSpanLeStableSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.DiffSpan
open GlobalTheory.PrinTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PrinTwo.DiffSpan.val_mul_le_val_mul_iff (a : kˣ) (w u : k) :
    valuation k ((a : k) * w) ≤ valuation k ((a : k) * u) ↔ valuation k w ≤ valuation k u := by sorry
