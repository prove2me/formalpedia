-- Prove2me | Theorems.hex_1b.hex_2f.Thm_GlobalTheory_Hk3_IntWitt_dvdPow_neg
-- name    : GlobalTheory.Hk3.IntWitt.dvdPow_neg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:40:58.870161+00:00
-- url     : https://prove2.me/theorems/1b2f20c7-216a-51fb-8489-acf4b738613a
-- title:
--   Int Witt: dvd Pow neg
-- statement:
--   The Int Witt construction uses the dvd Pow neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DvdPowZeroIff.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DvdPowZeroIff.lean#L24-L26

import Mathlib
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DvdPowZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.IntWitt
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.Hk3.IntWitt.dvdPow_neg {ϖ a : L} {k : ℕ} (ha : DvdPow ϖ k a) : DvdPow ϖ k (-a) := by sorry
