-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.extNorm_add_add_le_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:02:08.784221+00:00
-- url     : https://prove2.me/submissions/c5ce642e-6ec2-4c09-bfe8-7a7975be0eda

import Mathlib
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue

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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {σ : Set.Ioo (0 : ℝ) 1} (ρ : Set.Ioc (0 : ℝ) σ) (a b c : T.RobbaExt σ) :
    T.extNorm σ ρ (a + b + c) ≤ max (T.extNorm σ ρ a) (max (T.extNorm σ ρ b) (T.extNorm σ ρ c)) :=
  (T.extNorm_add_le ρ _ _).trans (max_le ((T.extNorm_add_le ρ _ _).trans
    (max_le_max le_rfl (le_max_left _ _))) (le_max_of_le_right (le_max_right _ _)))
end GroundTheory.PAdicHodge.TeichLift
