-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.pow_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:57:00.71913+00:00
-- url     : https://prove2.me/submissions/e1637063-d4b3-4df2-a816-fd9801365791

import Mathlib
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
import Theorems.hex_02.hex_b4.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_comp_a
import Theorems.hex_a8.hex_35.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_pow_succ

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
open GroundTheory.PAdicHodge.TeichLift
open UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F G : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution (d : ℕ) : (F.pow d).a = F.a * d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [pow_succ, comp_a, ih]; ring
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
