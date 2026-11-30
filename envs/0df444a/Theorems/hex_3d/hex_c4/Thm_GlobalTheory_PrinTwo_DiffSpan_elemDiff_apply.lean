-- Prove2me | Theorems.hex_3d.hex_c4.Thm_GlobalTheory_PrinTwo_DiffSpan_elemDiff_apply
-- name    : GlobalTheory.PrinTwo.DiffSpan.elemDiff_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:28:01.666449+00:00
-- url     : https://prove2.me/theorems/3dc4432a-e911-4e22-bdfd-85c92bc156cc
-- title:
--   Diff Span: elem Diff apply
-- statement:
--   The Diff Span construction uses the elem Diff apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferenceSpanLeStableSubspace.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferenceSpanLeStableSubspace.lean#L41-L42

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

theorem GlobalTheory.PrinTwo.DiffSpan.elemDiff_apply (c c' : k) (r : kˣ) (x : k) :
    elemDiff c c' r x = (ball c r).indicator 1 x - (ball c' r).indicator 1 x := by sorry
