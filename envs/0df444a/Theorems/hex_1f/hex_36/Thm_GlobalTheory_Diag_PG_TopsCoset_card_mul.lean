-- Prove2me | Theorems.hex_1f.hex_36.Thm_GlobalTheory_Diag_PG_TopsCoset_card_mul
-- name    : GlobalTheory.Diag.PG.TopsCoset.card_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:52:15.352405+00:00
-- url     : https://prove2.me/theorems/1f36bc9f-1852-556d-b129-281e4e8666fb
-- title:
--   Tops Coset: card mul
-- statement:
--   The Tops Coset construction uses the card mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SecondLabelsNonempty.lean#L129-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SecondLabelsNonempty.lean#L129-L153

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG
open Formalism.BasicNotions
variable (D : D7)

theorem GlobalTheory.Diag.PG.TopsCoset.card_mul {R : Ranks} {H : Host R} {J : ℕ} (h : TopsCoset H J) (hJ : J ≤ R.e) :
    H.TT.card * 2 ^ J = R.n := by sorry
