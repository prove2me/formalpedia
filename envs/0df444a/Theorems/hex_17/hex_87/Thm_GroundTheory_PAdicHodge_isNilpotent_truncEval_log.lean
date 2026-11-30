-- Prove2me | Theorems.hex_17.hex_87.Thm_GroundTheory_PAdicHodge_isNilpotent_truncEval_log
-- name    : GroundTheory.PAdicHodge.isNilpotent_truncEval_log
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:11:25.561848+00:00
-- url     : https://prove2.me/theorems/1787965c-7305-4d18-9cdc-2d60fdbaded6
-- title:
--   PAdic Hodge: is Nilpotent trunc Eval log
-- statement:
--   The PAdic Hodge construction uses the is Nilpotent trunc Eval log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/LogMul.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/LogMul.lean#L74-L76

import Mathlib
import Definitions.hex_ae.hex_20.Def_GroundTheory_PAdicHodge_BdRSeries
import Definitions.hex_7d.hex_d8.Def_GroundTheory_PAdicHodge_LogMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open PowerSeries
variable {S : Type*} [CommRing S] [Algebra ℚ S]

theorem GroundTheory.PAdicHodge.isNilpotent_truncEval_log {n : ℕ} {s : S} (hs : s ^ n = 0) :
    IsNilpotent (truncEval s hs (log ℚ)) := by sorry
