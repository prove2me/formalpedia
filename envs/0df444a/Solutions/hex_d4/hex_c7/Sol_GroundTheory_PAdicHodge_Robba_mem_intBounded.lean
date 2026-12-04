-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Robba.mem_intBounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:47:40.716146+00:00
-- url     : https://prove2.me/submissions/78efba55-c041-46b9-8ed3-5ee1af48798d

import Mathlib
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree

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
open Filter Topology Laurent Module
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.Robba
namespace GroundTheory.PAdicHodge.Robba
theorem _root_.solution {f : Robba K} : f ∈ intBounded K ↔ f ∈ bounded K ∧ norm1 f ≤ 1 := Iff.rfl
end GroundTheory.PAdicHodge.Robba
