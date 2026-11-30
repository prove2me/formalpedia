-- Prove2me | Theorems.hex_0b.hex_73.Thm_GlobalTheory_PD_CupAdj_card_ge
-- name    : GlobalTheory.PD.CupAdj.card_ge
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:48:31.293274+00:00
-- url     : https://prove2.me/theorems/0b736fda-5cbf-5f10-a758-c0d65a83cc4f
-- title:
--   Cup Adj: card ge
-- statement:
--   The Cup Adj construction uses the card ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechDifferentialAdjointCupProductPairing.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechDifferentialAdjointCupProductPairing.lean#L46-L47

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_ae.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechDifferentialAdjointCupProductPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.CupAdj

theorem GlobalTheory.PD.CupAdj.card_ge (d : ℕ) (j : Fin (d+1)) : (Finset.univ.filter (j ≤ ·)).card = d + 1 - j.val := by sorry
