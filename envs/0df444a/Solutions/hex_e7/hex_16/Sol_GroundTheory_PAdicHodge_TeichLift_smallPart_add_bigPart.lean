-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.smallPart_add_bigPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:54:42.407668+00:00
-- url     : https://prove2.me/submissions/717bdbb3-2790-42a0-b5c5-6e9017102533

import Mathlib
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Theorems.hex_c7.hex_ec.Thm_GroundTheory_PAdicHodge_TeichLift_splitS_add_splitB
import Theorems.hex_c1.hex_a0.Thm_GroundTheory_PAdicHodge_TeichLift_eq_num_mul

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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (θ : ℝ) (b : T.B) : T.smallPart θ b + T.bigPart θ b = b := by
  rw [smallPart, bigPart, ← add_mul, ← map_add, T.splitS_add_splitB, ← T.eq_num_mul]
end GroundTheory.PAdicHodge.TeichLift
