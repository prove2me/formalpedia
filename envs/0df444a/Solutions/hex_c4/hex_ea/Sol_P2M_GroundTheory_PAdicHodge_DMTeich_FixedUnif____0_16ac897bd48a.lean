-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif____0_16ac897bd48a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:38:49.966049+00:00
-- url     : https://prove2.me/submissions/853eb4d1-0da0-49c0-b2b6-b8e4edcc5c88

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic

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
open GroundTheory.PAdicHodge.DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.DMTeich.FixedUnif
variable {F : T.TeichFrob} (U : FixedUnif F)
namespace GroundTheory.PAdicHodge.DMTeich.FixedUnif
theorem _root_.solution : F.φ U.ϖ0 = U.ϖ0 := U.φ_fix
end GroundTheory.PAdicHodge.DMTeich.FixedUnif
