-- Prove2me | Theorems.hex_37.hex_b3.Thm_GlobalTheory_ScaleBoxPre_val_unit_pow
-- name    : GlobalTheory.ScaleBoxPre.val_unit_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:59:25.664228+00:00
-- url     : https://prove2.me/theorems/37b3f243-5da8-5973-803d-d72fb263695a
-- title:
--   Scale Box Pre: val unit pow
-- statement:
--   The Scale Box Pre construction uses the val unit pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalUniformizerBoxTransform.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalUniformizerBoxTransform.lean#L11-L12

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_e8.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalUniformizerBoxTransform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
noncomputable section
open GlobalTheory GlobalTheory.ScaleBoxPre
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.ScaleBoxPre.val_unit_pow (ϖ : kˣ) (m : ℕ) : valuation k ((ϖ ^ m : kˣ) : k) = valuation k (ϖ : k) ^ m := by sorry
