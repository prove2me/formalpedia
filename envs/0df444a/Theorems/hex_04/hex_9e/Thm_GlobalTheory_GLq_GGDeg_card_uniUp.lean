-- Prove2me | Theorems.hex_04.hex_9e.Thm_GlobalTheory_GLq_GGDeg_card_uniUp
-- name    : GlobalTheory.GLq.GGDeg.card_uniUp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:27:09.078995+00:00
-- url     : https://prove2.me/theorems/049e7969-0864-4dac-8d58-7e39a67e7f28
-- title:
--   GGDeg: card uni Up
-- statement:
--   The GGDeg construction uses the card uni Up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GgOneAndIsClass.lean#L45-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GgOneAndIsClass.lean#L45-L55

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b5.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GgOneAndIsClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.GGDeg
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.GGDeg.card_uniUp (n : ℕ) :
    (Finset.univ.filter fun u : Gn g n => IsUniUp (u : Mt g n)).card = ∏ i : Fin n, g ^ (i : ℕ) := by sorry
