-- Prove2me | Theorems.hex_0e.hex_3b.Thm_GlobalTheory_ScaleBoxPre_le_shift_up
-- name    : GlobalTheory.ScaleBoxPre.le_shift_up
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:59:06.598362+00:00
-- url     : https://prove2.me/theorems/0e3b6339-43d3-5cf0-b936-3ef824ac1e4f
-- title:
--   Scale Box Pre: le shift up
-- statement:
--   The Scale Box Pre construction uses the le shift up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalUniformizerBoxTransform.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalUniformizerBoxTransform.lean#L23-L28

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

theorem GlobalTheory.ScaleBoxPre.le_shift_up {ϖ : kˣ} {y : k} {N : ℕ} :
    valuation k (y * ((ϖ⁻¹ : kˣ) : k)) ≤ valuation k ((ϖ ^ N : kˣ) : k) ↔
      valuation k y ≤ valuation k ((ϖ ^ (N + 1) : kˣ) : k) := by sorry
