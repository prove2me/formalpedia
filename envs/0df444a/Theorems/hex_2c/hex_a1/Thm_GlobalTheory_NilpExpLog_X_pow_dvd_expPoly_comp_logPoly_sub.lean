-- Prove2me | Theorems.hex_2c.hex_a1.Thm_GlobalTheory_NilpExpLog_X_pow_dvd_expPoly_comp_logPoly_sub
-- name    : GlobalTheory.NilpExpLog.X_pow_dvd_expPoly_comp_logPoly_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:48:07.59704+00:00
-- url     : https://prove2.me/theorems/2ca1df94-9032-42ac-9d88-231debf2051f
-- title:
--   Nilp Exp Log: X pow dvd exp Poly comp log Poly sub
-- statement:
--   The Nilp Exp Log construction uses the X pow dvd exp Poly comp log Poly sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NilpotentExpLogSeries.lean#L45-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NilpotentExpLogSeries.lean#L45-L88

import Mathlib
import Definitions.hex_77.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpLogSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Finset
open GlobalTheory GlobalTheory.NilpExpLog

theorem GlobalTheory.NilpExpLog.X_pow_dvd_expPoly_comp_logPoly_sub (N : ℕ) :
    (X : ℚ[X]) ^ (N + 1) ∣ (expPoly (N + 1)).comp (logPoly (N + 1)) - (1 + X) := by sorry
