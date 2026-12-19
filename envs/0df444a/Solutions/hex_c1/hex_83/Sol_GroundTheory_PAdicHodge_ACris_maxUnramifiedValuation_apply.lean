-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.maxUnramifiedValuation_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T23:57:46.337025+00:00
-- url     : https://prove2.me/submissions/779ebe53-2a9b-489c-922a-82e07952e41f

import Mathlib
import Definitions.hex_6b.hex_91.Def_GroundTheory_PAdicHodge_BCrisTensorK
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Definitions.hex_ee.hex_7f.Def_GroundTheory_PAdicHodge_CyclotomicTower
import Definitions.hex_d5.hex_23.Def_GroundTheory_PAdicHodge_UnramifiedFrob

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
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
local notation "K₀" => maxUnramified p K
variable {K}
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (x : K₀) : maxUnramifiedValuation K x = maxUnramifiedValFun x := rfl
end GroundTheory.PAdicHodge.ACris
