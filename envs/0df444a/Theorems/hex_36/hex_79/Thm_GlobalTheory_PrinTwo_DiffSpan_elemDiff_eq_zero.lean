-- Prove2me | Theorems.hex_36.hex_79.Thm_GlobalTheory_PrinTwo_DiffSpan_elemDiff_eq_zero
-- name    : GlobalTheory.PrinTwo.DiffSpan.elemDiff_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:03:46.43151+00:00
-- url     : https://prove2.me/theorems/3679c45b-5016-48cb-ab38-2773fc4d8790
-- title:
--   Diff Span: elem Diff eq zero
-- statement:
--   The Diff Span construction uses the elem Diff eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferenceSpanLeStableSubspace.lean#L81-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferenceSpanLeStableSubspace.lean#L81-L93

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

theorem GlobalTheory.PrinTwo.DiffSpan.elemDiff_eq_zero {c c' : k} {r : kˣ} (h : valuation k (c' - c) ≤ valuation k (r : k)) :
    elemDiff c c' r = 0 := by sorry
