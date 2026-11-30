-- Prove2me | Theorems.hex_3b.hex_96.Thm_GlobalTheory_BlockType_blockChar_kOne
-- name    : GlobalTheory.BlockType.blockChar_kOne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:33:46.295449+00:00
-- url     : https://prove2.me/theorems/3b96e10e-3fb8-5346-bf87-b52204dc6689
-- title:
--   Block Type: block Char k One
-- statement:
--   The Block Type construction uses the block Char k One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValLeOneOfMemKO.lean#L91-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValLeOneOfMemKO.lean#L91-L114

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValLeOneOfMemKO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BlockType
open GlobalTheory.SplitWeil ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.BlockType.blockChar_kOne {r t : ℕ} (χ : kˣ →* ℂˣ) (hχ : IsTame χ) {h : GL (Fin (r + t)) k}
    (hh : h ∈ KOne k (Fin (r + t))) : blockChar χ h = 1 := by sorry
