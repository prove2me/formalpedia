-- Prove2me | solution 2 for GroundTheory.PAdicHodge.TeichLift.red_natCast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:19:45.226312+00:00
-- url     : https://prove2.me/submissions/e2c6e6e7-50f3-4d22-b505-8a6976e6b740

import Mathlib
import Definitions.hex_c2.hex_46.Def_GroundTheory_PAdicHodge_ExtRobbaTeich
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
set_option linter.style.haveILetI false
open GroundTheory GroundTheory.PAdicHodge
open Ideal
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CharP L p]
  [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
theorem solution (n : ℕ) : T.red (n : Γ) = (n : L) := by 
  exact map_natCast _ n
