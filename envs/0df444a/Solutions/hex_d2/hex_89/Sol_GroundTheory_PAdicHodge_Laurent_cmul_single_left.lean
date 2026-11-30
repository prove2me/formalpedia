-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.cmul_single_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:24:09.772619+00:00
-- url     : https://prove2.me/submissions/6f1718cb-4f82-49ef-bdfc-739a86c0a94f

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne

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
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {K}
open GroundTheory.PAdicHodge.Laurent
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (k : ℤ) (c : K) (x : ℤ → K) :
    cmul (Pi.single k c) x = fun n => c * x (n - k) := by
  funext n
  unfold cmul
  rw [tsum_eq_single k fun i hi => by simp [Pi.single_apply, hi]]
  simp
end GroundTheory.PAdicHodge.Laurent
