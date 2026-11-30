-- Prove2me | solution 1 for GlobalTheory.ValCount.vord_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:32:13.838729+00:00
-- url     : https://prove2.me/submissions/2dfd55b2-c03a-4bbf-9f5a-d2e171190195

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open IsLocalRing
open GlobalTheory GlobalTheory.ValCount
variable {K L : Type} [Field K] [Field L]
namespace GlobalTheory.ValCount
theorem _root_.solution (V : ValuationSubring L) [h : IsDiscreteValuationRing V] (x : L) :
    vord V x = WithZero.log (Ring.ordFrac V x) := dif_pos h
end GlobalTheory.ValCount
