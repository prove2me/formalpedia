-- Prove2me | Theorems.hex_01.hex_97.Thm_GlobalTheory_PrinTwo_Dilation_smul_ball_zero
-- name    : GlobalTheory.PrinTwo.Dilation.smul_ball_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:55:32.893163+00:00
-- url     : https://prove2.me/theorems/01978e06-7af5-4800-bf5f-de79da504a5a
-- title:
--   Dilation: smul ball zero
-- statement:
--   The Dilation construction uses the smul ball zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DilationDifferenceMemSpan.lean#L95-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DilationDifferenceMemSpan.lean#L95-L101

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

theorem GlobalTheory.PrinTwo.Dilation.smul_ball_zero (b t : kˣ) : b • ball (0 : k) t = ball (0 : k) (b * t) := by sorry
