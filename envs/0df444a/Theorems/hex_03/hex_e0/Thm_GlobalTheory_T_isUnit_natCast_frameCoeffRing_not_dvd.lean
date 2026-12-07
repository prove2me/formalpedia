-- Prove2me | Theorems.hex_03.hex_e0.Thm_GlobalTheory_T_isUnit_natCast_frameCoeffRing_not_dvd
-- name    : GlobalTheory.T.isUnit_natCast_frameCoeffRing_not_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:06:27.07807+00:00
-- url     : https://prove2.me/theorems/03e06484-0934-5d5a-9179-9fc44fa16dfd
-- title:
--   T: is Unit nat Cast frame Coeff Ring not dvd
-- statement:
--   The T construction uses the is Unit nat Cast frame Coeff Ring not dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitNatCastFrameCoeffRingNotDvdStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitNatCastFrameCoeffRingNotDvdStatement.lean#L7-L8

import Mathlib
import Definitions.hex_61.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNatCastFrameCoeffRingNotDvd
import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_9b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNatCastFrameCoeffRingNotDvdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isUnit_natCast_frameCoeffRing_not_dvd : ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [DecidableEq ι] (N : ℕ) (F : Frame l ι N), F.Ok → ∀ n : ℕ, ¬ l ∣ n → IsUnit (n : F.O) := by sorry
