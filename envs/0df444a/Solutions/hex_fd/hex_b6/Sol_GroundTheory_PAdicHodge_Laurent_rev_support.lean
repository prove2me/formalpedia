-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.rev_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:13:18.986361+00:00
-- url     : https://prove2.me/submissions/dc2d5d22-d548-4e7b-b2c8-97c8c4a541fe

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision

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
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {P : ℤ → K} {L H : ℤ} {τ : ℝ}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (hs : ∀ n, n < L ∨ H < n → P n = 0) :
    ∀ n, n < -H ∨ -L < n → rev P n = 0 := fun n hn => hs (-n) (by omega)
end GroundTheory.PAdicHodge.Laurent
