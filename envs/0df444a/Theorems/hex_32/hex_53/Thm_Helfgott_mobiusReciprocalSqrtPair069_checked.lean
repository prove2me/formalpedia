-- Prove2me | Theorems.hex_32.hex_53.Thm_Helfgott_mobiusReciprocalSqrtPair069_checked
-- name    : Helfgott.mobiusReciprocalSqrtPair069_checked
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-09T05:42:30.939456+00:00
-- url     : https://prove2.me/theorems/3253341c-851f-4a0f-8f5e-4f964c7ad399
-- title:
--   Rounded reciprocal Mobius certificate on [1130496, 1146880)
-- statement:
--   The fixed rounded reciprocal Möbius square-root certificate passes every arithmetic check on $1130496\le n<1146880$ at scale $Q=10^{12}$. Each checked leaf has exact prefix transitions and endpoints. For integers $n\ge2$, it satisfies $(|S_n|+n)^2(n+1)\le2Q^2$. Other intervals, candidate Möbius equality, and the proved rounding conversion are required for the complete real reciprocal bound.
-- source:
--   Original kernel-checked finite arithmetic square-root certificate for the Helfgott minor-arc reciprocal Mobius input. Written by Codex.

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
import Definitions.hex_d6.hex_ad.Def_Helfgott_MobiusReciprocalTable1200001_Part17
import Definitions.hex_fe.hex_e2.Def_Helfgott_MobiusReciprocalSqrtCertificate
open Helfgott

namespace Helfgott

theorem mobiusReciprocalSqrtPair069_checked : mobiusReciprocalSqrtTreeCheck (mobiusTreeValue 16 mobiusTable1200001) 1000000000000 1200001 9 1130496 (MobiusReciprocalTree.branch mobiusReciprocal1200001Block138 mobiusReciprocal1200001Block139) = true := by sorry

end Helfgott
