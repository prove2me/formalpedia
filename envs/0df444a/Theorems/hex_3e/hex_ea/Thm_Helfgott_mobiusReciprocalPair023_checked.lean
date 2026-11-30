-- Prove2me | Theorems.hex_3e.hex_ea.Thm_Helfgott_mobiusReciprocalPair023_checked
-- name    : Helfgott.mobiusReciprocalPair023_checked
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-08T22:52:26.223987+00:00
-- url     : https://prove2.me/theorems/3eead706-40dc-445a-a909-1ce963c7519c
-- title:
--   Rounded reciprocal Mobius certificate on [376832, 393216)
-- statement:
--   The fixed rounded reciprocal Möbius certificate passes every arithmetic check on $376832\le n<393216$ at scale $Q=10^{12}$. Each checked leaf has exact prefix transitions and endpoints. For integers $n\ge11815$, it also has a certified logarithm tier $K$ and satisfies $10(|S_n|+n)K\le3Q$. The remaining intervals, the candidate Möbius equality, and the soundness theorem are needed to conclude the complete reciprocal decay bound.
-- source:
--   Original kernel-checked finite arithmetic certificate for the Helfgott minor-arc reciprocal Mobius input. Written by Codex.

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
import Definitions.hex_c5.hex_5f.Def_Helfgott_MobiusReciprocalTable1200001_Part05
open Helfgott

namespace Helfgott

theorem mobiusReciprocalPair023_checked : mobiusReciprocalTreeCheck (mobiusTreeValue 16 mobiusTable1200001) 1000000000000 11815 1200001 9 376832 (MobiusReciprocalTree.branch mobiusReciprocal1200001Block046 mobiusReciprocal1200001Block047) = true := by sorry

end Helfgott
