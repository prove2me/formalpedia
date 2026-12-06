-- Prove2me | Theorems.hex_2c.hex_57.Thm_GlobalTheory_ExpFrame_Frame_isUnit_natCast_of_not_dvd
-- name    : GlobalTheory.ExpFrame.Frame.isUnit_natCast_of_not_dvd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T18:54:04.586656+00:00
-- url     : https://prove2.me/theorems/2c57baf4-abcc-57a2-8460-c87a1256e8da
-- title:
--   Frame: is Unit nat Cast of not dvd
-- statement:
--   The Frame construction uses the is Unit nat Cast of not dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitNatCastFrameCoeffRingNotDvd.lean#L7-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitNatCastFrameCoeffRingNotDvd.lean#L7-L26

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_61.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNatCastFrameCoeffRingNotDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative
open GlobalTheory GlobalTheory.ExpFrame GlobalTheory.ExpFrame.Frame

theorem GlobalTheory.ExpFrame.Frame.isUnit_natCast_of_not_dvd : ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [DecidableEq ι] (N : ℕ) (F : Frame l ι N), F.Ok →
    ∀ n : ℕ, ¬ l ∣ n → IsUnit (n : F.O) := by sorry
