-- Prove2me | Theorems.hex_06.hex_62.Thm_GlobalTheory_PosOpen_hermForm_smul_real
-- name    : GlobalTheory.PosOpen.hermForm_smul_real
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:30:37.402628+00:00
-- url     : https://prove2.me/theorems/0662b40b-f27a-592a-8d37-b5f63703acb1
-- title:
--   Pos Open: herm Form smul real
-- statement:
--   The Pos Open construction uses the herm Form smul real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyPosDefHermFormNearZeroMatrix.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyPosDefHermFormNearZeroMatrix.lean#L8-L12

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyPosDefHermFormNearZeroMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PELU
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm)
open GlobalTheory GlobalTheory.PosOpen

theorem GlobalTheory.PosOpen.hermForm_smul_real {g : ℕ} (N : Matrix (Fin g) (Fin g) ℂ) (r : ℝ) (z : Fin g → ℂ) :
    hermForm N ((r : ℂ) • z) ((r : ℂ) • z) = ((r * r : ℝ) : ℂ) * hermForm N z z := by sorry
