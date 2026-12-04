-- Prove2me | Theorems.hex_37.hex_e0.Thm_GlobalTheory_ScaleBoxPre_le_shift_down
-- name    : GlobalTheory.ScaleBoxPre.le_shift_down
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:58:27.049638+00:00
-- url     : https://prove2.me/theorems/37e0aa73-ba37-5767-a2db-bf27d15b8507
-- title:
--   Scale Box Pre: le shift down
-- statement:
--   The Scale Box Pre construction uses the le shift down property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalUniformizerBoxTransform.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalUniformizerBoxTransform.lean#L14-L21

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

theorem GlobalTheory.ScaleBoxPre.le_shift_down {ϖ : kˣ} {y : k} {N : ℕ} (hN : 1 ≤ N) :
    valuation k ((ϖ : k) * y) ≤ valuation k ((ϖ ^ N : kˣ) : k) ↔
      valuation k y ≤ valuation k ((ϖ ^ (N - 1) : kˣ) : k) := by sorry
