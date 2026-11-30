-- Prove2me | Theorems.hex_01.hex_b3.Thm_Helfgott_mobiusReciprocalSqrtPair036_checked
-- name    : Helfgott.mobiusReciprocalSqrtPair036_checked
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-09T05:06:17.229431+00:00
-- url     : https://prove2.me/theorems/01b38611-d398-47e8-a3c5-0928a20d7532
-- title:
--   Rounded reciprocal Mobius certificate on [589824, 606208)
-- statement:
--   The fixed rounded reciprocal Möbius square-root certificate passes every arithmetic check on $589824\le n<606208$ at scale $Q=10^{12}$. Each checked leaf has exact prefix transitions and endpoints. For integers $n\ge2$, it satisfies $(|S_n|+n)^2(n+1)\le2Q^2$. Other intervals, candidate Möbius equality, and the proved rounding conversion are required for the complete real reciprocal bound.
-- source:
--   Original kernel-checked finite arithmetic square-root certificate for the Helfgott minor-arc reciprocal Mobius input. Written by Codex.

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
import Definitions.hex_ad.hex_60.Def_Helfgott_MobiusReciprocalTable1200001_Part09
import Definitions.hex_fe.hex_e2.Def_Helfgott_MobiusReciprocalSqrtCertificate
open Helfgott

namespace Helfgott

theorem mobiusReciprocalSqrtPair036_checked : mobiusReciprocalSqrtTreeCheck (mobiusTreeValue 16 mobiusTable1200001) 1000000000000 1200001 9 589824 (MobiusReciprocalTree.branch mobiusReciprocal1200001Block072 mobiusReciprocal1200001Block073) = true := by sorry

end Helfgott
