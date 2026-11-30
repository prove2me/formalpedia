-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.tildeFrob_tildeOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:43:44.144411+00:00
-- url     : https://prove2.me/submissions/8d326a31-4699-4d0e-ac8b-b0f2a85f9d9a

import Mathlib
import Definitions.hex_41.hex_0a.Def_GroundTheory_PAdicHodge_ExtRobbaFixedTerm
import Definitions.hex_ab.hex_d3.Def_GroundTheory_PAdicHodge_ExtRobbaFixedSum
import Definitions.hex_97.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaFixedBridge
import Theorems.hex_0e.hex_42.Thm_GroundTheory_PAdicHodge_TeichLift_ofRad_ofAll_eq
import Theorems.hex_03.hex_24.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_extFrob_ofAll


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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {T}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution {b : T.B} (hb : T.ConvAll b) :
    F.tildeFrob (T.tildeOf b hb) = T.tildeOf (F.toB b) (F.convAll_toB hb) := by
  rw [tildeOf, tildeOf, F.tildeFrob_ofRad, F.extFrob_ofAll]
  exact ofRad_ofAll_eq _ _ _ _
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
