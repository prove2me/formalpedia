-- Prove2me | Theorems.hex_28.hex_43.Thm_Helfgott_grp0_book
-- name    : Helfgott.grp0_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T10:59:16.606896+00:00
-- url     : https://prove2.me/theorems/2843666b-b621-50e5-9945-51f0b1cabb80
-- title:
--   PsiFinite chain segment grp0
-- statement:
--   ## PsiFinite kernel-walk segment 0
--
--   One verified `Step` of the finite Chebyshev psi certificate campaign (RSBounds/PsiFinite/Campaign/T1, segment grp%d). The step transports an enclosure of `psi` from one checkpoint to the next. This node isolates segment 0 so the full chain can be assembled from cached theorem nodes.
-- source:
--   RSBounds/PsiFinite/Campaign/T1/Asm/G0.lean (grp0)

import Mathlib
import Definitions.hex_db.hex_fb.Def_Helfgott_PZL5_1
open PsiFinite

open PsiFinite

namespace Helfgott

theorem grp0_book : Step 10000 ⟨10013396693262983521053440538486993, 10013396693263160145856910841316409, 9210340371976077481578637322766, 9210340371976219110227839171900⟩ 252061456 ⟨252063587637086204585738958932462461815, 252063675887183405766683623590982769868, 19345183488759275057739773609639, 19345183488759416686389077051788⟩ := by sorry

end Helfgott
