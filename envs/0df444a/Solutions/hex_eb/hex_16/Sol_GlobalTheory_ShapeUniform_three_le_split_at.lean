-- Prove2me | solution 1 for GlobalTheory.ShapeUniform.three_le_split_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:13:06.790587+00:00
-- url     : https://prove2.me/submissions/9eafd4b4-e255-478f-901e-79773047b7c3

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CapLeWidth
import Definitions.hex_05.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThreeLeSplitAt
import Theorems.hex_d1.hex_b2.Thm_Formalism_MainNotions_SizesAt_eleven_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.BasicNotions Formalism.MainNotions.G Classical
open GlobalTheory GlobalTheory.ShapeUniform
variable {eps : ℝ} (Fm : FamP eps) {x : ℝ}
namespace GlobalTheory.ShapeUniform
theorem _root_.solution (h0 : 0 < eps) (hx : (3 : ℝ) ^ (5 / eps) ≤ x) (h1 : Fm.x1 < x)
    (i : Fm.Ix x) : 3 ≤ (Fm.D x i).host.splitBound := by
  have h11 := Formalism.MainNotions.SizesAt.eleven_le (Fm.sizes x h1 i)
  omega
end GlobalTheory.ShapeUniform
