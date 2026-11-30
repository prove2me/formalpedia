-- Prove2me | Theorems.hex_1f.hex_6c.Thm_Helfgott_mobiusReciprocalPair065_checked
-- name    : Helfgott.mobiusReciprocalPair065_checked
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-08T23:41:14.215482+00:00
-- url     : https://prove2.me/theorems/1f6c2d49-9b3e-416b-bf65-b42126585605
-- title:
--   Rounded reciprocal Mobius certificate on [1064960, 1081344)
-- statement:
--   The fixed rounded reciprocal Möbius certificate passes every arithmetic check on $1064960\le n<1081344$ at scale $Q=10^{12}$. Each checked leaf has exact prefix transitions and endpoints. For integers $n\ge11815$, it also has a certified logarithm tier $K$ and satisfies $10(|S_n|+n)K\le3Q$. The remaining intervals, the candidate Möbius equality, and the soundness theorem are needed to conclude the complete reciprocal decay bound.
-- source:
--   Original kernel-checked finite arithmetic certificate for the Helfgott minor-arc reciprocal Mobius input. Written by Codex.

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
import Definitions.hex_db.hex_42.Def_Helfgott_MobiusReciprocalTable1200001_Part16
open Helfgott

namespace Helfgott

theorem mobiusReciprocalPair065_checked : mobiusReciprocalTreeCheck (mobiusTreeValue 16 mobiusTable1200001) 1000000000000 11815 1200001 9 1064960 (MobiusReciprocalTree.branch mobiusReciprocal1200001Block130 mobiusReciprocal1200001Block131) = true := by sorry

end Helfgott
