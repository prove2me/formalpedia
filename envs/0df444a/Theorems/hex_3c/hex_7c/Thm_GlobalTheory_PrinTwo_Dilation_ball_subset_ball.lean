-- Prove2me | Theorems.hex_3c.hex_7c.Thm_GlobalTheory_PrinTwo_Dilation_ball_subset_ball
-- name    : GlobalTheory.PrinTwo.Dilation.ball_subset_ball
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:56:05.970926+00:00
-- url     : https://prove2.me/theorems/3c7ce7be-3ea8-408d-8d26-802c5d5bfe91
-- title:
--   Dilation: ball subset ball
-- statement:
--   The Dilation construction uses the ball subset ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DilationDifferenceMemSpan.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DilationDifferenceMemSpan.lean#L56-L62

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_f2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilationDifferenceMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.Dilation
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PrinTwo.Dilation.ball_subset_ball {c : k} {s t : kˣ} (hc : c ∈ ball (0 : k) t)
    (hst : valuation k (s : k) ≤ valuation k (t : k)) : ball c s ⊆ ball (0 : k) t := by sorry
