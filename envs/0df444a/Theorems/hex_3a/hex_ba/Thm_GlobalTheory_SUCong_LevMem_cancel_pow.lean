-- Prove2me | Theorems.hex_3a.hex_ba.Thm_GlobalTheory_SUCong_LevMem_cancel_pow
-- name    : GlobalTheory.SUCong.LevMem.cancel_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:08:06.579062+00:00
-- url     : https://prove2.me/theorems/3aba8b17-5090-58c2-a6a7-aa6251905b92
-- title:
--   Lev Mem: cancel pow
-- statement:
--   The Lev Mem construction uses the cancel pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapMemSkewTrace.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapMemSkewTrace.lean#L17-L21

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_48.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapMemSkewTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SUCong GlobalTheory.SUCong.LevMem
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.SUCong.LevMem.cancel_pow {ϖ : A} (h : ∀ a : A, ϖ * a = 0 → a = 0) (k : ℕ) {a : A}
    (ha : ϖ ^ k * a = 0) : a = 0 := by sorry
